import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 9002893894868871446548) (lf 57349)) (node (lf 11142328850567594852390) (lf 9297861653864642740240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129756131049668) (lf 1080963973643681832) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449927727) (lf 1004413776705437704) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 3408255) (lf 15838576700) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 837755296490422296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 117659958689846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 122610042732614) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 107214463729704) (lf 9002839868166017318962) (lf 85771907383428)) (node (lf 35738222026805) (lf 109956800512024) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 7527109350565335220276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975724) (lf 74771488800776) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269911) (lf 963877534855512118) (lf 1099008059235991612) (lf 1269911)) (node (lf 57730333745223) (lf 9150422815860589019164) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 8855365002464456196160) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 990899676335603724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3359067) (lf 9002983966861419020308) (lf 1335431)) (node (lf 16107700398) (lf 112159850332176) (lf 16107700398) (lf 16107700398)) (node (lf 647241) (lf 1116998268757737512) (lf 647241) (lf 647241)) (node (lf 16175194349) (lf 1004400583371014164) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797112474035109892) (lf 927848735286345744) (lf 115462277578826) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 131948911853592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621101206) (lf 12885590080) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 113643491687329514818043960) (lf 1062972122370768988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84626873552489231146975240) (lf 138551552344104) (lf 882806686732550200) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 117653516222488) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 8043699249423435006004) (lf 6241755165) (lf 6241755165)) (node (lf 2056439) (lf 7969939270536971042824) (lf 2056439) (lf 2056439))) (node (node (lf 270361) (lf 927851487487967304) (lf 8117540277710028996676) (lf 270361)) (node (lf 118760746287240) (lf 8043699236229295472668) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642281) (lf 9298086864632337252424) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 93468420816916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 101166478721066) (lf 13221568645)) (node (lf 133603213598867) (lf 7084387473004291375120) (lf 133603213598867) (lf 133603213598867)) (node (lf 63227757764691) (lf 136347495596072) (lf 63227757764691) (lf 63227757764691)) (node (lf 9224480056519836713138) (lf 1826876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 109964249595928) (lf 134156257230956) (lf 13892968591)) (node (lf 66524279119913) (lf 16912449560) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 119860458373196) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 8707529810309797806088) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 13826023502) (lf 7969939296925250109496) (lf 12550627467)) (node (lf 581699) (lf 1080949679992406044) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 9298023804341949300790) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 491532) (lf 1056889) (lf 1056889))) (node (node (lf 88859811120682653817520134) (lf 117658683621460) (lf 9002956974950468698186) (lf 88859811120682653817520134)) (node (lf 8634058124478226456770) (lf 9298140883638609985564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 963882476215369804) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 7231871355800711905300) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 107764488110136) (lf 22541666164743)) (node (lf 64325524299797) (lf 927820693713305616) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995625029) (lf 105565196386356) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 1099000916034355242) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013723795) (lf 878300893853155356) (lf 8707836071577133973542) (lf 12013723795)) (node (lf 67624059232307) (lf 1135007169977434136) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626072694859) (lf 138552827412566) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 6567788562548890320904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 927848737299611694) (lf 107759119401020) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 138548935098396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 9150449853951027707962) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 972870983906312204) (lf 3227907) (lf 3227907))) (node (node (lf 1400875) (lf 810727101253746704) (lf 9003074076237361938520) (lf 1400875)) (node (lf 6241755205) (lf 16643981352) (lf 6241755205) (lf 6241755205)) (node (lf 132507057873101) (lf 9298276019115222040654) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522881) (lf 828743702276407316) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3162451) (lf 7748542319452104507412) (lf 548869)) (node (lf 11745452175) (lf 864770297587630096) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 918836583665713192) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1099000913752653832) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 107212047581200) (lf 115461874925636) (lf 5033517067)) (node (lf 135802102669491) (lf 981870486713761816) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 105565599039546) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 1004418179181199434) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 107214866432040) (lf 7969939293626715226162) (lf 1237015)) (node (lf 68723570860085) (lf 1135017065582231576) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869909) (lf 7379562419573154644020) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609204256988) (lf 882780298453483528) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1237135) (lf 1135014320695902262) (lf 107759119417412) (lf 1237135)) (node (lf 4899512329) (lf 864776895999770652) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 1116998268757901376) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 945866977925742604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3244381) (lf 93469628776486) (lf 1597579)) (node (lf 16107700368) (lf 131951059927056) (lf 16107700368) (lf 16107700368)) (node (lf 647185) (lf 109956800512040) (lf 647185) (lf 647185)) (node (lf 7852679251) (lf 122605479182356) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 1080971122617221136) (lf 118761349382226) (lf 5301739535)) (node (lf 31339772813337) (lf 12080021528) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882133) (lf 136352327729216) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 828737101985054728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210760) (lf 12214255651) (lf 8117450199120411656248) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 1117010363385823256) (lf 1581121) (lf 1581121)) (node (lf 68725718556701) (lf 8855364995867386429492) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 9003001974662858768392) (lf 2023663) (lf 2023663))) (node (node (lf 12953329821) (lf 927853686511222860) (lf 8707854102468317904964) (lf 12953329821)) (node (lf 99739700883462732043010058) (lf 7896134290838605381660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807456308923179341512744) (lf 1117002666804412488) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457321) (lf 107762072190996) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 118758665027626) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 7600923328666862616592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605361377491) (lf 1135043453861691432) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306045013) (lf 14966931530) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2214731789) (lf 13086916632) (lf 828753594928267302) (lf 2214731789)) (node (lf 66524816023577) (lf 918833285130780696) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006221000) (lf 13825114190) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255135803) (lf 101164197019656) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 14362894422) (lf 972878681561825336) (lf 1286173)) (node (lf 1663171) (lf 98966515908636) (lf 1663171) (lf 1663171)) (node (lf 1056861) (lf 7600977392753112088630) (lf 1056861) (lf 1056861)) (node (lf 1056833) (lf 14093533196) (lf 1056833) (lf 1056833))) (node (node (lf 127005875298439) (lf 136350381572180) (lf 9002983996548232970314) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 11677319208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1135019264605585484) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 765693307493105684) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 118759604551736) (lf 40134926082057)) (node (lf 134702322573461) (lf 9150512881256066826256) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 12080283700) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863540) (lf 1004413779926663224) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 9002812842170206535722) (lf 14161436819)) (node (lf 67623924949035) (lf 1135009369000722456) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 136355548954736) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 747672311913824264) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 1135014320159031342) (lf 972888576092618812) (lf 990879889489084564)) (node (lf 47834057990151) (lf 7084360458003596869660) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 7527172407557188288576) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 909828284765110284) (lf 3211529) (lf 3211529))) (node (node (lf 129205167055019) (lf 963849490866044944) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241755149) (lf 900818886352863272) (lf 6241755149) (lf 6241755149)) (node (lf 139104396091597) (lf 1117012562409111636) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227973) (lf 81368558567444) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 7969939277134040809492) (lf 77978150488493595035746308)) (node (lf 16040452239) (lf 79170474672144) (lf 16040452239) (lf 16040452239)) (node (lf 5302181903) (lf 1116994970222805032) (lf 5302181903) (lf 5302181903)) (node (lf 16040911055) (lf 122608700391436) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 13087408144) (lf 129755526299716) (lf 13624369291)) (node (lf 100617327796375) (lf 327704) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713788950) (lf 12482936890) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440393833) (lf 1099000918181838922) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 113262784528424) (lf 882806686598266936) (lf 5838921751)) (node (lf 68723839311901) (lf 981896874993221656) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294605) (lf 8855301945472603127860) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007727) (lf 882780300735184904) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 8117477227315245695044) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 9298023790048298139676) (lf 5973286921) (lf 5973286921)) (node (lf 1892455) (lf 7600977402648716738632) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 1098989367538040844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3408225) (lf 107763280150566) (lf 1089541)) (node (lf 92487031319405306755432466) (lf 7379508356586416799760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 925773) (lf 112155823800360) (lf 925773) (lf 925773)) (node (lf 16846332147) (lf 1004423673115541524) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 13086556184) (lf 120960775323736) (lf 9731956875)) (node (lf 66524816023607) (lf 13422362648) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973401625) (lf 13422461000) (lf 5973401625) (lf 5973401625)) (node (lf 136905641107641) (lf 1062924286097981448) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107144219) (lf 12886237248) (lf 972878680487936056) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 10469310492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 121510733389981) (lf 1080962874132299828) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 81367887151116) (lf 1958079) (lf 1958079))) (node (node (lf 352291) (lf 981896882039767116) (lf 1098989367538040902) (lf 352291)) (node (lf 129206509478091) (lf 9298086840443081441308) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 9298122893429356281928) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 118757188632596) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 107764085456946) (lf 4765048839)) (node (lf 31339638579221) (lf 7600959357463881646096) (lf 31339638579221) (lf 31339638579221)) (node (lf 981902380672499858) (lf 109962840309806) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582258228) (lf 14967079004) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1204243) (lf 131954482479128) (lf 7453367402570055188518) (lf 1204243)) (node (lf 136902151184567) (lf 1080962874132037656) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006221000) (lf 138552290541646) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980598971) (lf 111059801817096) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477261) (lf 16107724912) (lf 1062950674377801784) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 109961632350236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 9150512902146787754038) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 15838576652) (lf 17249018097) (lf 17249018097))) (node (node (lf 1035927981061849222) (lf 1135024766928781398) (lf 972892975212986450) (lf 1035927981061849222)) (node (lf 7315497035) (lf 12885426216) (lf 7315497035) (lf 7315497035)) (node (lf 9224444023324234301610) (lf 9298276018015710412876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178813) (lf 7748434233061047418900) (lf 3178813) (lf 3178813)))) (node (node (node (lf 110510650499205) (lf 3219847) (lf 134152767569976) (lf 110510650499205)) (node (lf 1098979476296319124) (lf 1080943082922999824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133264076821) (lf 136351522422836) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 122608700407876) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 981891931620196380) (lf 828755796904312874) (lf 46731190542357)) (node (lf 138001260109995) (lf 105558753935384) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 819750795330633774) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 7231952413996934955016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 981891933230809140) (lf 1098993765584617532) (lf 270359)) (node (lf 98531217821732469624815622) (lf 8043591149838238384156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 9150485886046581620800) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 1062950674377408524) (lf 3195149) (lf 3195149))) (node (node (lf 1053944579064422562) (lf 85771570872336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551661581) (lf 981883680853491752) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 9150666042126304673878) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3162439) (lf 81370840268820) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 9002956945263654748180) (lf 1335429)) (node (lf 16174817455) (lf 98965710602256) (lf 16174817455) (lf 16174817455)) (node (lf 130856783569038) (lf 927847081589604392) (lf 130856783569038) (lf 130856783569038)) (node (lf 1974385) (lf 122610311200780) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 878304191582781456) (lf 14764703814) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 109955994943512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 138550948364346) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528305946681) (lf 1099000918718709842) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 119859854393384) (lf 990893079265771576) (lf 14429642887)) (node (lf 532543) (lf 113255335444504) (lf 532543) (lf 532543)) (node (lf 6241820749) (lf 8855337974269622157364) (lf 6241820749) (lf 6241820749)) (node (lf 2105591) (lf 1098953083654291464) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 927848738507571264) (lf 8117513256112264724548) (lf 4362346525)) (node (lf 118760746287240) (lf 8855337961075482624028) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911015) (lf 7896134315027861192776) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1062968266563715084) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 120957419880486) (lf 1409392645)) (node (lf 102816485367955) (lf 7896017190651223769104) (lf 102816485367955) (lf 102816485367955)) (node (lf 925713) (lf 981897974504865832) (lf 925713) (lf 925713)) (node (lf 16577880243) (lf 14966734898) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 107214463729688) (lf 14764802140) (lf 11745222795)) (node (lf 35737953542185) (lf 14362001432) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 138551887888456) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812229816) (lf 7231790284410349322248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550643867) (lf 13423370312) (lf 7969903268128231079992) (lf 12550643867)) (node (lf 12953526433) (lf 864776894657396764) (lf 12953526433) (lf 12953526433)) (node (lf 121510666272924) (lf 7527136373262611120182) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 11140382732) (lf 8658067569) (lf 8658067569))) (node (node (lf 1466531) (lf 963883583041880142) (lf 1098999263142838342) (lf 1466531)) (node (lf 129206375243915) (lf 1116978477548601372) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 7896134317226884448332) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 134150351650836) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11946229810) (lf 11208351879)) (node (lf 64324987412501) (lf 7600977371862391160848) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076883) (lf 131953073193006) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641320629) (lf 16376389748) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 107212853018652) (lf 909818391173873702) (lf 10134659219)) (node (lf 136352328261814) (lf 918834384642424856) (lf 136352328261814) (lf 136352328261814)) (node (lf 67626206978131) (lf 16643981396) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 9127657480) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 16913031292) (lf 909834881834975292) (lf 51131384569869)) (node (lf 125907840344261) (lf 117658213859356) (lf 125907840344261) (lf 125907840344261)) (node (lf 876579) (lf 9298276005921082507318) (lf 876579) (lf 876579)) (node (lf 3162371) (lf 828753594659684364) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241161) (lf 1135039060579942512) (lf 1098993765584797778) (lf 57727112241161)) (node (lf 42336231399437) (lf 688168) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408012) (lf 1117005965339295822) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375425) (lf 7231952420594004721684) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960357789828) (lf 3506557) (lf 14093533244) (lf 109960357789828)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 109963377180726) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 1004423676336767044) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371454885892) (lf 1335336) (lf 8117540263416377835562) (lf 83418980840616371454885892)) (node (lf 1126004372998078634) (lf 1116998268757737496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138003407855771) (lf 7379517383576880857140) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 828737105206640648) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 900827140072210486) (lf 1098997064119550012) (lf 1319063)) (node (lf 57729259987013) (lf 819740899725983772) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 8855355995265201438784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 6979813388) (lf 3326221) (lf 3326221))) (node (node (lf 1433647) (lf 7379400270195359711248) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 864791188308672552) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 122609640030271) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 7969876226739257507860) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 945837291111759892) (lf 90117)) (node (lf 11142328850567594852366) (lf 9664004112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129757137707210) (lf 1116992771199516712) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449731119) (lf 1004418174752014344) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3441023) (lf 16375513148) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 864776894657298456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 131953610063926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 122610311200838) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703378) (lf 100066497314856) (lf 972875381952970802) (lf 98966516703378)) (node (lf 35738222026781) (lf 963880277192015896) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 837768492375031860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 990866690986704904) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 981891933365026870) (lf 945863679390826564) (lf 1269903)) (node (lf 57729259986953) (lf 9297996768450533867548) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 9150512907644345892928) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1062957271447273484) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3391835) (lf 9003001981259928535060) (lf 1597575)) (node (lf 16107552912) (lf 113259361976336) (lf 16107552912) (lf 16107552912)) (node (lf 7583948873) (lf 1135012667535654952) (lf 7583948873) (lf 7583948873)) (node (lf 17248952557) (lf 860288693830090772) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474236461060) (lf 107212048072720) (lf 118760812511306) (lf 9887797112474236461060)) (node (lf 1515577) (lf 136347495235608) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 117660629778496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 1099008066416705644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054144109948558278664) (lf 11678277678) (lf 7453367412465659838520) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 131948912214040) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 8855355988668131672116) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431))) (node (node (lf 270353) (lf 1080973872671359048) (lf 972885278631592004) (lf 270353)) (node (lf 1663051) (lf 8855355975473992138780) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 963880277192114248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 97866467393556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 11408998442) (lf 13221666949)) (node (lf 6863008549520194945170) (lf 9297996761853464100880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033618214931) (lf 138546787287080) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 13154902084) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 112161125400600) (lf 6789167522324991524902) (lf 7600842263877932630150)) (node (lf 66524279119897) (lf 819754091852234776) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 131955086458956) (lf 5973286937) (lf 5973286937)) (node (lf 8389615707) (lf 91268592222216) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 1335380) (lf 8117513249515194957880) (lf 14698111115)) (node (lf 614467) (lf 1116978477548240924) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 7600959378354602573878) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 13153894412) (lf 8658034753) (lf 8658034753))) (node (node (lf 100617059360903) (lf 117660831105108) (lf 8117540281008563880010) (lf 100617059360903)) (node (lf 8043708269824413548682) (lf 9150666010240467468316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 981896874993287244) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 7748380189865518874644) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 12348604472) (lf 22541666230281)) (node (lf 93091568025198314593337364) (lf 7896134284241535614992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045651) (lf 109963242962996) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461493) (lf 1004413779524010034) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 9002983976757023670310) (lf 14161207443)) (node (lf 33539064422427) (lf 864793387331960856) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072694811) (lf 131956025983066) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 6789149491433807593480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 107214061338670) (lf 1098986069003108412) (lf 121506840682645)) (node (lf 1026930679425286276) (lf 7379481341585722294300) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 9298077849736501100602) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 972875381952888844) (lf 3285391) (lf 3285391))) (node (node (lf 10994736874783047434250) (lf 864770297587499024) (lf 1099008059235991656) (lf 10994736874783047434250)) (node (lf 7315497029) (lf 16912449576) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639757) (lf 981902372551442516) (lf 139104127639757) (lf 139104127639757)) (node (lf 3547567) (lf 8707691946493453205524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3227987) (lf 7969903248337021779988) (lf 90119)) (node (lf 16040452267) (lf 900799095143464976) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 927843783054671912) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 122605478772748) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 878287698908119056) (lf 118760409858116) (lf 11476787339)) (node (lf 101717107859607) (lf 1080949679992307736) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 109963645616186) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 1004421477716131914) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 105564055535656) (lf 8117513246216660074546) (lf 3691192343)) (node (lf 68723570860061) (lf 927853678659469336) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869901) (lf 7527136372163099492404) (lf 6241869901) (lf 6241869901)) (node (lf 1056891) (lf 7748515291257270468616) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 918841538850160698) (lf 1098986069003124804) (lf 1564823)) (node (lf 57730333745221) (lf 8043645193033766928412) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 9150666030031676768320) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 972888576092618764) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3277149) (lf 97867675353126) (lf 1335443)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 7583948817) (lf 1080973869248479272) (lf 7583948817) (lf 7583948817)) (node (lf 7852679219) (lf 1004413777510744084) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 1135014318145765392) (lf 120960372670546) (lf 5301723147)) (node (lf 66524279136309) (lf 12214255640) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603545) (lf 138551351017536) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 74770817318920) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107194376) (lf 12215148598) (lf 882806689014251576) (lf 84628054252200188107194376)) (node (lf 35738222010401) (lf 1135026961187029016) (lf 35738222010401) (lf 35738222010401)) (node (lf 68725718491165) (lf 9298086853637220974644) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 1062924286098735112) (lf 2023647) (lf 2023647))) (node (node (lf 12953329809) (lf 112155823800355) (lf 9003002007648207601732) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 8043708243428550230044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 1135017065582329928) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 9932685332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 11409358890) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 864770298930003984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 98967723868206) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 14966997074) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 117658683621400) (lf 7231952430489609371686) (lf 9731956873)) (node (lf 66524279021593) (lf 927840484519739416) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564376776) (lf 117661569302606) (lf 14564376776) (lf 14564376776)) (node (lf 16980599027) (lf 9127297032) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 14631067738) (lf 990893080071340088) (lf 33537051025429)) (node (lf 1728707) (lf 100066027552796) (lf 1728707) (lf 1728707)) (node (lf 761889) (lf 918834385179476022) (lf 761889) (lf 761889)) (node (lf 17249050873) (lf 14496235532) (lf 17249050873) (lf 17249050873))) (node (node (lf 819750800901554310) (lf 136352529055828) (lf 8707854105766852788298) (lf 819750800901554310)) (node (lf 1679437) (lf 12080021544) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 8855401037858544992332) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 6789203541226405904404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 120958627840056) (lf 79791760605864921497911300)) (node (lf 134702591025301) (lf 9298086833846011674640) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 117659824472116) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498612) (lf 122608700391484) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 828755793951522858) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 900825483422728216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 138554572243056) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 765686710423339016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120957017759898) (lf 878301994975412276) (lf 990902974870536252) (lf 120957017759898)) (node (lf 98531217821735768226848834) (lf 7379508363183486566428) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 7600959383852160712768) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 972878680487821324) (lf 3293449) (lf 3293449))) (node (node (lf 129204361715851) (lf 1080943082922508304) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315496973) (lf 918833285130780712) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 1135026961187029076) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260741) (lf 909808493555843092) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 8117513229723985657876) (lf 1106053)) (node (lf 96218744414351) (lf 1080943082922639376) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783569098) (lf 1135009369000722472) (lf 130856783569098) (lf 130856783569098)) (node (lf 16040911023) (lf 122609103093772) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 878297594512916496) (lf 134153572876356) (lf 13624500363)) (node (lf 135801968418983) (lf 98959536488472) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104419557713690646) (lf 119859250413626) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926621122665) (lf 1004421478253002834) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 10939433000) (lf 909828284765143096) (lf 12282159251)) (node (lf 68723570810909) (lf 1080976068271767576) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605909) (lf 9150449850652492824628) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 972852292208869384) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 981891933633462330) (lf 8707773037675025088580) (lf 1318945)) (node (lf 7047028745) (lf 7600959364060951412764) (lf 7047028745) (lf 7047028745)) (node (lf 7047274567) (lf 918844280784126024) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 972892974139195404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3440993) (lf 11140644902) (lf 872488965)) (node (lf 102816619602099) (lf 7527082309176361648144) (lf 102816619602099) (lf 102816619602099)) (node (lf 630801) (lf 1080976068271767592) (lf 630801) (lf 630801)) (node (lf 16443662547) (lf 1099000914557960212) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 1335320) (lf 14496366680) (lf 9731956871)) (node (lf 31339772715033) (lf 13690830872) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882121) (lf 117661166649416) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956054201) (lf 81372987424776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107389979) (lf 12885450816) (lf 101162049650744) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 810733698323644444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053766813) (lf 1135006070466052148) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 882786895388639244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 417827) (lf 1080976073842098252) (lf 1098993765584617542) (lf 417827)) (node (lf 113813212455051) (lf 963856087936303132) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449976939) (lf 9150666034429723279432) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 120956211920916) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 11945951282) (lf 9597689991)) (node (lf 64325255864371) (lf 900799095949033488) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089988771729391762) (lf 112161863598126) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 1564776) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 136352529055768) (lf 7748515307749944885286) (lf 3422724115)) (node (lf 136902151184565) (lf 1116991671687872536) (lf 136902151184565) (lf 136902151184565)) (node (lf 16644776136) (lf 14362001492) (lf 16644776136) (lf 16644776136)) (node (lf 16846315739) (lf 115457848393736) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 16644333688) (lf 1098979471933636664) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 112160655638556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 981884780365381686) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 16375513100) (lf 17249018049) (lf 17249018049))) (node (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8707836095766389784658) (lf 8486322024707295297670)) (node (lf 5167996941) (lf 13422362664) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 963883575726997582) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 801722104512135188) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 13153894460) (lf 79174032212100)) (node (lf 1098979476296319124) (lf 1116971880478834704) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610181) (lf 138550545711156) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 1080971123422527516) (lf 8707691958588081111082) (lf 46732801155093)) (node (lf 138001260109979) (lf 963875879145439256) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 8855337970971087274030) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 828737102924939272) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 1135014320561684532) (lf 990910671452045372) (lf 221207)) (node (lf 1646665) (lf 8855247889082935050268) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 7600977398250670227520) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 1098979471933243404) (lf 3244301) (lf 3244301))) (node (node (lf 1053937981793255562) (lf 6641530507245635469328) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468941) (lf 1080962874132037672) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399416012) (lf 122605479125012) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3211591) (lf 1098959680723976212) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 8117540251321749930004) (lf 1597573)) (node (lf 16174669969) (lf 100065222246416) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998050958) (lf 105558753935400) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194665) (lf 129757338238988) (lf 7584194665) (lf 7584194665))) (node (node (lf 81000833945388945089052676) (lf 878307490117713936) (lf 852038) (lf 81000833945388945089052676)) (node (lf 9076653869361651925158) (lf 112155286634520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621101266) (lf 109964048269376) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66527500640313) (lf 1004423677678944344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 131954482479144) (lf 101162049568824) (lf 14429905047)) (node (lf 516155) (lf 963883575726948376) (lf 516155) (lf 516155)) (node (lf 8389369941) (lf 7600977391653600460852) (lf 8389369941) (lf 8389369941)) (node (lf 2105583) (lf 7748542312855034740744) (lf 2105583) (lf 2105583))) (node (node (lf 270365) (lf 1080971125838446656) (lf 945863680867319876) (lf 270365)) (node (lf 13490487432) (lf 7600977378459460927516) (lf 13490487432) (lf 13490487432)) (node (lf 16577781927) (lf 8043708267617806041160) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 1062970465587003404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 11140923430) (lf 4630618117)) (node (lf 133603213615283) (lf 8855247882485865283600) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396716463577138528272) (lf 1080977167783411752) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16846315731) (lf 12819300408) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 107214597963800) (lf 134155183489116) (lf 13892706443)) (node (lf 35737953542169) (lf 14630469656) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901717) (lf 113263388508236) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521802424) (lf 7748299118475156291592) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698127515) (lf 13691543628) (lf 909828286778523704) (lf 14698127515)) (node (lf 17248559289) (lf 927827290380107804) (lf 17248559289) (lf 17248559289)) (node (lf 138553297944732) (lf 7600923349557583544374) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 11408850956) (lf 1056893) (lf 1056893))) (node (node (lf 1368103) (lf 981897981551394894) (lf 129749620686918) (lf 1368103)) (node (lf 120410416439435) (lf 1134992876326518812) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960523) (lf 8043708269816829296716) (lf 7449960523) (lf 7449960523)) (node (lf 3162419) (lf 6272640663966070390804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 129754318340146) (lf 11208417415)) (node (lf 33538930286613) (lf 918813494458548240) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369477) (lf 136351119769646) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 828755794152849450) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 10940022812) (lf 7969939287029645459494) (lf 10403094675)) (node (lf 136352328261812) (lf 927841584031383576) (lf 136352328261812) (lf 136352328261812)) (node (lf 51133398278171) (lf 16912449620) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 129751499767816) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 878301994572759086) (lf 945863679390810172) (lf 85837127537679366701088780)) (node (lf 112713432342661) (lf 119857237147676) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 7527136375461634375738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 909818389160312844) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 702640708586242064) (lf 990910672257384536) (lf 57728185999369)) (node (lf 59929625469003) (lf 14362001448) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 8855401038958056620110) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408193) (lf 828743699994705940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960827576454) (lf 3539325) (lf 14496235580) (lf 109960827576454)) (node (lf 31339772796967) (lf 9298239956233342550032) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 112162400469046) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 548904) (lf 9003001993354556440618) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 1135012667535654936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407790235) (lf 819754093865517108) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653533) (lf 8707691939896383438856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319055) (lf 918841538581725238) (lf 1062970465587003452) (lf 1319055)) (node (lf 40136939708425) (lf 7084387479601361141788) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 9150503900445091135552) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 129749620326412) (lf 3178773) (lf 3178773))) (node (node (lf 25841409253391) (lf 7600761199080276983824) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 900819985864507432) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 122604673400840) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 8117450179329202356244) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 1062930883168223252) (lf 155653)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464516) (lf 1135007169977434152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 1004423672310235144) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3506559) (lf 13153910852) (lf 2885787659)) (node (lf 101717107957927) (lf 900805692213133336) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 136351656640566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880247) (lf 134148203790399) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966046916740) (lf 107214597963816) (lf 1098976173398392882) (lf 98966046916740)) (node (lf 68723839311931) (lf 1080973869248479256) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 8855274923874838855732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 74773770502152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564827) (lf 1080971125167358006) (lf 972885277557702724) (lf 1564827)) (node (lf 5973286981) (lf 7527136358968959959068) (lf 5973286981) (lf 5973286981)) (node (lf 7315693637) (lf 9298086860234290741312) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 129749620408332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1062930883168501780) (lf 1204363)) (node (lf 131954281660560) (lf 9664364560) (lf 131954281660560) (lf 131954281660560)) (node (lf 5302198289) (lf 918844280247222312) (lf 5302198289) (lf 5302198289)) (node (lf 140753663541484) (lf 122605479100436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 963877532305375248) (lf 13556842570) (lf 1171471)) (node (lf 35737953558581) (lf 138546786926616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 119859653066816) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 666607512983797768) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210772) (lf 12080930868) (lf 7748515317645549535288) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 136347495596056) (lf 1564855) (lf 1564855)) (node (lf 68725718556749) (lf 9298077846437966217268) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 8117540244724680163336) (lf 2056415) (lf 2056415))) (node (node (lf 532513) (lf 1080973874818842696) (lf 8707836088069808390212) (lf 532513)) (node (lf 50033081294923) (lf 9298077833243826683932) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 981894675970031688) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 101165002326036) (lf 3309863) (lf 3309863)))) (node (node (node (lf 107762072748165) (lf 3260777) (lf 107763548586026) (lf 107762072748165)) (node (lf 8929061901273753084066) (lf 7379562399781945344016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438002440724053245970) (lf 1117024657037197352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 14966882372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 112163272884248) (lf 765703200144965670) (lf 1187857)) (node (lf 35737953443865) (lf 864790088797028376) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 136353133035596) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 93467615510536) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 1597524) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 680003) (lf 1134992876326158364) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 7896107283534492270646) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 573452) (lf 1056881) (lf 1056881))) (node (node (lf 127005875364007) (lf 119859854393428) (lf 972888577166475338) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 9298239962830412316700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1080976068271833164) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 7969741118750436147220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 111063023042616) (lf 40133852274697)) (node (lf 101716973740181) (lf 8043708236831480463376) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995624981) (lf 112162266251316) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 1062972119552196658) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 7231925411090868355114) (lf 12013756563)) (node (lf 67624059232299) (lf 963872580610506776) (lf 67624059232299) (lf 67624059232299)) (node (lf 12765696388745191374874) (lf 136354072559706) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727329235005) (lf 7231871349203642138632) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87971467575444) (lf 981891932828155950) (lf 118753161953340) (lf 87971467575444)) (node (lf 1026932878448541828) (lf 783712102706954268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 9298239979323086733370) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 101159096745996) (lf 3326211) (lf 3326211))) (node (node (lf 10994736881380117200906) (lf 927820693310210064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167947789) (lf 819754091852234792) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091621) (lf 1080981565829988436) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 9002839851673342902292) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 8117477200926966628372) (lf 155655)) (node (lf 11745419407) (lf 918813493921382416) (lf 11745419407) (lf 11745419407)) (node (lf 7449731147) (lf 102260219002920) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 1826828) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 107212047712272) (lf 120959433146436) (lf 13624270987)) (node (lf 135802102669479) (lf 1116978477548142616) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 112162668904506) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 1004423676739420234) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 107215269134376) (lf 9002956961756329164850) (lf 5838675991)) (node (lf 35738221977629) (lf 112155823800344) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389369947) (lf 7600923348458071916596) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 7969876220142187741192) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 927848738104918074) (lf 7748542345840383574084) (lf 1564815)) (node (lf 57729259970569) (lf 8855301932278463594524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9298239982621621616704) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 990902974870536204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3318163) (lf 101166210285606) (lf 1597587)) (node (lf 32439284441139) (lf 138548129792016) (lf 32439284441139) (lf 32439284441139)) (node (lf 630857) (lf 1117002666804314152) (lf 630857) (lf 630857)) (node (lf 7718199347) (lf 1004418175557320724) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 107212852920344) (lf 14093713490) (lf 5301723143)) (node (lf 35737953558569) (lf 12482723864) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 112163608428616) (lf 5973401673) (lf 5973401673)) (node (lf 141303956283609) (lf 990866690986311688) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 13087719478) (lf 8707746009480191049784) (lf 1269787)) (node (lf 70922862567481) (lf 1117024657037197336) (lf 70922862567481) (lf 70922862567481)) (node (lf 105181121517887267174711324) (lf 963869282075836468) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023615) (lf 9932275724) (lf 2023615) (lf 2023615))) (node (node (lf 105563922071696) (lf 112163272949836) (lf 1098986069003403332) (lf 105563922071696)) (node (lf 99740291233316286277107722) (lf 8855364982673246896156) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487591464) (lf 8855401035659521736776) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 111060607123476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 101167015591986) (lf 4764852231)) (node (lf 1482805) (lf 9298023783451228373008) (lf 1482805) (lf 1482805)) (node (lf 133605361344659) (lf 102266258800686) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 14497079384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805715081) (lf 117660831105048) (lf 8707691956389057855526) (lf 10805715081)) (node (lf 106115288719541) (lf 98961684070424) (lf 106115288719541) (lf 106115288719541)) (node (lf 16644776150) (lf 131955220676686) (lf 16644776150) (lf 16644776150)) (node (lf 16980599019) (lf 107761266884616) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 14631329882) (lf 8707854095871248138296) (lf 33537051025421)) (node (lf 1613893) (lf 102265050841116) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 927841584434233398) (lf 729121) (lf 729121)) (node (lf 17249050865) (lf 14764703756) (lf 17249050865) (lf 17249050865))) (node (node (lf 1035927981531652258) (lf 138551552344148) (lf 9003002010946742485066) (lf 1035927981531652258)) (node (lf 5167996997) (lf 12214255656) (lf 5167996997) (lf 5167996997)) (node (lf 16846250155) (lf 9298140910026889052236) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 801722101559345172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 12348883000) (lf 79791760605869319544422404)) (node (lf 101167217918100) (lf 963849490866536464) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133264076869) (lf 119858847760436) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135041812513980596) (lf 122609640030268) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 107212853379100) (lf 7231952432688632627242) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 918839882200645656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 138555109113976) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 801715507442368520) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120956816408724) (lf 927848737702264884) (lf 111057654333500) (lf 120956816408724)) (node (lf 98530627489893313900199942) (lf 7527082315773431414812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 900825484228100160) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 990893079265738764) (lf 3326217) (lf 3326217))) (node (node (lf 129205167022219) (lf 1116971880478343184) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468997) (lf 927840484519739432) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368016167116) (lf 1117024657037197396) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293509) (lf 945837291111677972) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 945837292588253204) (lf 1138821)) (node (lf 8781505959233624260750) (lf 1134986279256391696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122059683872910) (lf 900825483422728232) (lf 122059683872910) (lf 122059683872910)) (node (lf 16040714415) (lf 122609640030220) (lf 16040714415) (lf 16040714415))) (node (node (lf 909820593553129611) (lf 878300893047848976) (lf 13556596806) (lf 909820593553129611)) (node (lf 135801968418967) (lf 100059182333976) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 131953878499386) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 1004423677276291154) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 13086916648) (lf 945857082320977976) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 1117004865827602456) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 51133398294557) (lf 7600959377255090946100) (lf 51133398294557) (lf 51133398294557)) (node (lf 14093889000144529899582) (lf 74773770584072) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 2214830105) (lf 1080971125435793466) (lf 9002920942854914785348) (lf 2214830105)) (node (lf 119310502109321) (lf 900805693018800156) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 8855355999663247949896) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 990910671452045324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 111061815083046) (lf 1409359877)) (node (lf 100617462112403) (lf 7600869285471334072336) (lf 100617462112403) (lf 100617462112403)) (node (lf 925769) (lf 1117004865827602472) (lf 925769) (lf 925769)) (node (lf 16443662515) (lf 12819152934) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 1597464) (lf 129756868477016) (lf 11745239183)) (node (lf 66524279136297) (lf 13825064984) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106505241) (lf 131954818023496) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058410315284696) (lf 6789068426640514777096) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361555) (lf 13087801408) (lf 1062950674377523256) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 819740897712603164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053652125) (lf 8855401024664405458996) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105473) (lf 945837291111350284) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 1135019269370642508) (lf 990910671452045382) (lf 1368227)) (node (lf 129207314784459) (lf 981870486714220572) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255283307) (lf 9298239987019668127816) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 9932963860) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 118759201898546) (lf 10134560903)) (node (lf 33538661834773) (lf 8855337954478412857360) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970752647314) (lf 113261375242286) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676543674628493180980) (lf 1826920) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 138551552344088) (lf 8117450189224807006246) (lf 5570207763)) (node (lf 105565532897460) (lf 864791188308672536) (lf 105565532897460) (lf 105565532897460)) (node (lf 1794139) (lf 14630469716) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 118756383326216) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 16644595832) (lf 9003074058645175894072) (lf 51129237020685)) (node (lf 97926681115941660810297348) (lf 113260167282716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 8855401025763917086774) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 765703198936973324) (lf 17248952513) (lf 17248952513))) (node (node (lf 31338833174537) (lf 1135026965952036954) (lf 9002984000946279481426) (lf 31338833174537)) (node (lf 51132458688581) (lf 13690830888) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 981897974504915022) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309885) (lf 9002812830075578630164) (lf 3309885) (lf 3309885)))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 573500) (lf 900799099506311300)) (node (lf 134152566751380) (lf 1134986279256752144) (lf 134152566751380) (lf 134152566751380)) (node (lf 48933972254741) (lf 102266795671606) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1004418178778546244) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 8117450191423830261802) (lf 46732801187861)) (node (lf 138001260044443) (lf 981890277923356696) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 963865983540953134) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 7453313342881852227592) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10551816850932691550222) (lf 878304194132918326) (lf 118754235842620) (lf 10551816850932691550222)) (node (lf 4899528773) (lf 9297969746852769595420) (lf 4899528773) (lf 4899528773)) (node (lf 1990851) (lf 918839882737614912) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 118753161871372) (lf 3260685) (lf 3260685))) (node (node (lf 1053944578863022218) (lf 6862891436130552741904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 1135006070465789992) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135037413930598604) (lf 1826879) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227975) (lf 882786895523250196) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 972858890352525332) (lf 1138823)) (node (lf 16174817425) (lf 105562780467216) (lf 16174817425) (lf 16174817425)) (node (lf 647245) (lf 981890277923356712) (lf 647245) (lf 647245)) (node (lf 8657969261) (lf 134155384815628) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887797105876965343236) (lf 900827137522073616) (lf 15838576710) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 113254932480024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917878962176150) (lf 112163071557696) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955258445950943320) (lf 1062972122102333528) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 963870385950048390) (lf 136350381572136) (lf 1062950674377441336) (lf 963870385950048390)) (node (lf 516151) (lf 1080977167783411736) (lf 516151) (lf 516151)) (node (lf 6241820701) (lf 918833285667848244) (lf 6241820701) (lf 6241820701)) (node (lf 2105567) (lf 909801898499457032) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 1116999922857476160) (lf 8707809066472044118084) (lf 2214797329)) (node (lf 118760746287240) (lf 918820091528314908) (lf 118760746287240) (lf 118760746287240)) (node (lf 135255904018598) (lf 8855365006862502707272) (lf 135255904018598) (lf 135255904018598)) (node (lf 3473695) (lf 129749620686860) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 129753513033766) (lf 4630683653)) (node (lf 102816619585683) (lf 9297969740255699828752) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 1117005965339246632) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 14966784056) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 107214866432024) (lf 15838576744) (lf 11745222791)) (node (lf 66524816023605) (lf 16107044888) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385241) (lf 13690896460) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315055288) (lf 8117233999950018412552) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550627475) (lf 13691805772) (lf 8707773031077955321912) (lf 12550627475)) (node (lf 1153027620231119008) (lf 85767544438812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135028616763637916) (lf 8855301946572114755638) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067521) (lf 11945787404) (lf 8658067521) (lf 8658067521))) (node (node (lf 30239724216359) (lf 1080977173353726030) (lf 7969939306820854759498) (lf 30239724216359)) (node (lf 129206509461643) (lf 8043744272225569259548) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 8855365009061525962828) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 6567788569145960087572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 747680011046158471) (lf 3277173) (lf 134152364916786) (lf 747680011046158471)) (node (lf 64325524332597) (lf 8855355968876922372112) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610195) (lf 138550143057966) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 860288695306485802) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 13087506460) (lf 9002956955159259398182) (lf 12013707411)) (node (lf 1531963) (lf 1080963973643681816) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 131955757547606) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 134149546344456) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 878304193596047406) (lf 972885277557686332) (lf 85837127663781805736280084)) (node (lf 1026932878649893058) (lf 131951865233436) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 7600923351756606799930) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 972868784883023884) (lf 3195139) (lf 3195139))) (node (node (lf 10920940896786378440712) (lf 79167521751056) (lf 9003002018643323879512) (lf 10920940896786378440712)) (node (lf 51132458688525) (lf 14630469672) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 9150666037728258162766) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440961) (lf 7748461254658811691028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109960827576452) (lf 3359103) (lf 14764703804) (lf 109960827576452)) (node (lf 30239992635415) (lf 85764591550488) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 113261912113206) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 122609103093830) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 1597480) (lf 828760191998033970) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 918844280247222296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 8855256909476329340980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 9002839845076273135624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 927848737836482614) (lf 1098999263142838332) (lf 1564833)) (node (lf 7047028807) (lf 7527109337371195686940) (lf 7047028807) (lf 7047028807)) (node (lf 7315726437) (lf 9298077853035035983936) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 909834881834975244) (lf 3227925) (lf 3227925))) (node (node (lf 61026049810471) (lf 702640712344371216) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464516) (lf 918834384642424872) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 1004384089891045384) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 882786897804951572) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 1098959680724058132) (lf 286725)) (node (lf 11745452199) (lf 819734300642836496) (lf 11745452199) (lf 11745452199)) (node (lf 129757137707204) (lf 864793387331960872) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175194343) (lf 1062972116733624328) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3539327) (lf 111063828348996) (lf 5033271307)) (node (lf 101717107957911) (lf 963856087935844376) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 134155384815686) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703364) (lf 102265520603176) (lf 8117450195821876772914) (lf 98966516703364)) (node (lf 33539064504349) (lf 1117002666804314136) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 9297996781644673400884) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1062924286098374664) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826971) (lf 1116999922186387510) (lf 990899676335620164) (lf 1826971)) (node (lf 7047028805) (lf 7600923335263932383260) (lf 7047028805) (lf 7047028805)) (node (lf 7852564549) (lf 981890277923520576) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 134148203790348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3539291) (lf 1098959680724336660) (lf 1335435)) (node (lf 131954281660560) (lf 119856431841296) (lf 131954281660560) (lf 131954281660560)) (node (lf 925775) (lf 927851479636181032) (lf 925775) (lf 925775)) (node (lf 1990771) (lf 1004410478975811604) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 134153975529546) (lf 3154255887)) (node (lf 31339772813353) (lf 11677319192) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 131954281152576) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 9126903816) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252196339615170568) (lf 13087703092) (lf 7969876246530466807864) (lf 84628054252196339615170568)) (node (lf 1564847) (lf 1080981565829988376) (lf 1564847) (lf 1564847)) (node (lf 51132995575837) (lf 927840484922605620) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 972852293282758664) (lf 2056383) (lf 2056383))) (node (node (lf 10805813393) (lf 1117002671837872200) (lf 9002983993249698086980) (lf 10805813393)) (node (lf 58829979639883) (lf 927827290783072284) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 1080973869248577608) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424553) (lf 9932603412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3309929) (lf 111062083518506) (lf 1105927)) (node (lf 8929043885775664726162) (lf 7527136352371890192400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020455122562727954) (lf 1135039055815114792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 1826886) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 113262784528408) (lf 801731997163995174) (lf 1140957193)) (node (lf 66524816023593) (lf 900818886352863256) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762043081) (lf 138552156323916) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255266907) (lf 97865662087176) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 14362632278) (lf 8117540271112959230008) (lf 8043618171440365453450)) (node (lf 1614019) (lf 95667980976156) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 8855337975369133785142) (lf 761945) (lf 761945)) (node (lf 8657969217) (lf 13556596748) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005338427527) (lf 131954482479188) (lf 8707836091368343273546) (lf 127005338427527)) (node (lf 8634058123378647646346) (lf 9298275991627431346204) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 1117004865827668044) (lf 16040943819) (lf 16040943819)) (node (lf 3473719) (lf 9002758786880050085908) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 115461069619256) (lf 40134926016521)) (node (lf 134702591025331) (lf 8855364976076177129488) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 113261777895476) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 909832140437930040) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161240211) (lf 900827138327379996) (lf 7748434245155675324458) (lf 14161240211)) (node (lf 32439015923739) (lf 1116994970222805016) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388745191309338) (lf 138553095848026) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68726792364093) (lf 747672309632122888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 1080971124630487086) (lf 6979895356) (lf 990879889489084564)) (node (lf 47834058006599) (lf 6862999529118679597084) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 9298276008120105762874) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 882806686598234124) (lf 3178761) (lf 3178761))) (node (node (lf 102816082649227) (lf 79170474541072) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628109) (lf 864790088797028392) (lf 7315628109) (lf 7315628109)) (node (lf 132507057823949) (lf 1117010363385823316) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195205) (lf 882786895388966932) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 9002920916466635718676) (lf 155659)) (node (lf 16040452263) (lf 927820693310341136) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1080966172666970152) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 122607894986764) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 10939924496) (lf 13154189380) (lf 11476885643)) (node (lf 135802102669463) (lf 1134992876326060056) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788998) (lf 113262180548666) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 1098989367538040895) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 109964249595944) (lf 9003001997752602951730) (lf 5838659603)) (node (lf 68723839311925) (lf 963882476215304216) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241869853) (lf 864790090139303988) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 8117450172732132589576) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 107214866645050) (lf 7969903274725300846660) (lf 1826959)) (node (lf 7047159881) (lf 9150449837458353291292) (lf 7047159881) (lf 7047159881)) (node (lf 134156258156740) (lf 9298276011418640646208) (lf 134156258156740) (lf 134156258156740)) (node (lf 3391773) (lf 1062960569982205964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 11140562982) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 7084360451406527102992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583932489) (lf 927853678659469352) (lf 7583932489) (lf 7583932489)) (node (lf 16577896691) (lf 1004421474092253204) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 10939072536) (lf 134154512400466) (lf 5301985295)) (node (lf 35737953558553) (lf 12885426200) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901719) (lf 113263120072776) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283577) (lf 74773770108936) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 12483584058) (lf 9002893914660080746552) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 1135039055815114776) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103053766861) (lf 981883680853753908) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 828743699054886924) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 963882483530252364) (lf 945866977925742662) (lf 319523)) (node (lf 120410416455883) (lf 9150512887853136592924) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807751488355205353373736) (lf 9150548940839411433544) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309867) (lf 115458653700116) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 11945869362) (lf 4764917767)) (node (lf 33538930286643) (lf 7527172381168909221904) (lf 33538930286643) (lf 33538930286643)) (node (lf 1089990970954113218) (lf 105564793733166) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 14967046232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170760) (lf 119859854393368) (lf 1062940778772791334) (lf 87970662170760)) (node (lf 136901614297269) (lf 963869282075574296) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221000) (lf 136353267253326) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599003) (lf 9127378952) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 16107462768) (lf 9003002001051137835064) (lf 51131384569883)) (node (lf 97926681115943860034904130) (lf 105563585773596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337443753328672) (lf 8855364996966898057270) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249050817) (lf 851980) (lf 17249050817) (lf 17249050817))) (node (node (lf 1035923583015338118) (lf 1080981571400237142) (lf 8117540285406610391122) (lf 1035923583015338118)) (node (lf 6241755211) (lf 12482723880) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 9150666036628746534988) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 7231925398996240449556) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 129754720993336) (lf 110510650499207)) (node (lf 134152768102578) (lf 981863889644453904) (lf 134152768102578) (lf 134152768102578)) (node (lf 64327672078421) (lf 131953475846196) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982748852) (lf 122610311200828) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 8117396148228301717546) (lf 29139004497941)) (node (lf 102816351084699) (lf 927847081589604376) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 810743596075876398) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 828737102253850632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120957017759892) (lf 963877534721294388) (lf 972892974139195452) (lf 120957017759892)) (node (lf 98531217785703672605851654) (lf 810733700471226396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 8855337980866691924032) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 101162049536012) (lf 3178765) (lf 3178765))) (node (node (lf 837765199679471754) (lf 702640709391581200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458639373) (lf 98961684070440) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 1135043453861691476) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 972858889278554132) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 8707809040083765051412) (lf 1204357)) (node (lf 12953444497) (lf 95667175669776) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998050958) (lf 918839882200645672) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 122610042732556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 878301992559493136) (lf 14496235590) (lf 42333143965709)) (node (lf 135801968320663) (lf 105557411561496) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 136351925076026) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 117660831105064) (lf 972878680487854136) (lf 12282159239)) (node (lf 11658900736126696718364) (lf 1135019264605519896) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68725718605853) (lf 900818887158333492) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 1062924286098456584) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 1135014320964337722) (lf 7969939303522319876164) (lf 2214830097)) (node (lf 14497161412) (lf 7896107269240841109532) (lf 14497161412) (lf 14497161412)) (node (lf 6912794663) (lf 927851480038883400) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 118754235842572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 118758396592166) (lf 4630585349)) (node (lf 133602945179827) (lf 810727103401459728) (lf 133602945179827) (lf 133602945179827)) (node (lf 598033) (lf 113255335444520) (lf 598033) (lf 598033)) (node (lf 16577880275) (lf 14966669354) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 107214061027352) (lf 134154915053656) (lf 13892722831)) (node (lf 66524279136281) (lf 688152) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 136352864600136) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284664) (lf 666607515668217864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361547) (lf 13423108168) (lf 1098979471933358136) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 837755296490520604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138553297944780) (lf 7379562420672666271798) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067577) (lf 972858889278226444) (lf 8658067577) (lf 8658067577))) (node (node (lf 1400995) (lf 113262784577614) (lf 118754235842630) (lf 1400995)) (node (lf 120410282221707) (lf 1080949679992766492) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 927853679062138956) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 129752305074196) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 120958225186866) (lf 11208302727)) (node (lf 64325524299827) (lf 9298059812248247402512) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 11677630510) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 15839518828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 89620666974236) (lf 9002893904764476096550) (lf 5570453523)) (node (lf 136351858475188) (lf 900819985864507416) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398278219) (lf 16107044948) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 120955406614536) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 16912769148) (lf 107756837699644) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 10469670940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 9150666024534118629430) (lf 942187) (lf 942187)) (node (lf 1157563659344281792) (lf 801731996492808204) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 57728185999399) (lf 1117024662070427760) (lf 9003002015344788996178) (lf 57728185999399)) (node (lf 59928551710789) (lf 13825065000) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 1080977167783460942) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3350935) (lf 828743699323617300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 13556596796) (lf 900799099506311300)) (node (lf 134152768102548) (lf 9150548910053085855760) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327403610133) (lf 105565330604086) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798647) (lf 1004421477313478724) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 327715) (lf 8117513241818613563434) (lf 83418980840614172431630340)) (node (lf 855786745484361882) (lf 1080969471201902616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 7084369478396991160372) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 7969822176946659196936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 878307492667850806) (lf 1062968266563715132) (lf 1319067)) (node (lf 48933166964805) (lf 7379517370382741323804) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 8043699256020504772672) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 120952453562380) (lf 3293453) (lf 3293453))) (node (node (lf 8633913991695749628042) (lf 7084252365015470014480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 837769590141796392) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399366860) (lf 122609103093823) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3260743) (lf 7748515297854340235284) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 8707836061681529323540) (lf 1204359)) (node (lf 12886327440) (lf 109960827043856) (lf 12886327440) (lf 12886327440)) (node (lf 7583948877) (lf 1080969471201902632) (lf 7583948877) (lf 7583948877)) (node (lf 13577380161132323242088) (lf 14966489108) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474236461066) (lf 918841536031588368) (lf 16375513158) (lf 9887797112474236461066)) (node (lf 9076653869361651826838) (lf 5637472280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 113262583201856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 1099000919121363032) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759285257) (lf 136352529055784) (lf 1098979471933276216) (lf 31337759285257)) (node (lf 516143) (lf 1117005965339246616) (lf 516143) (lf 516143)) (node (lf 8389369933) (lf 7896125296833490157620) (lf 8389369933) (lf 8389369933)) (node (lf 2105535) (lf 9002920909869565952008) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 927851485340483656) (lf 9002956971651933814852) (lf 4362346521)) (node (lf 14497161352) (lf 7896125283639350624284) (lf 14497161352) (lf 14497161352)) (node (lf 66528037642313) (lf 9150512912042392404040) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 91269397528596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 134151559610406) (lf 10000343173)) (node (lf 133603213631667) (lf 819734302656217104) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618231379) (lf 131948912214056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1564732) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 107215269134360) (lf 16375513192) (lf 13892706439)) (node (lf 31339638497305) (lf 16643981336) (lf 31339638497305) (lf 31339638497305)) (node (lf 66526426865689) (lf 117661435084876) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410180837560) (lf 666607518621007880) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14698111123) (lf 13825761358) (lf 9002920936257845018680) (lf 14698111123)) (node (lf 565315) (lf 981870486713860124) (lf 565315) (lf 565315)) (node (lf 138553297830044) (lf 9150449851752004452406) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658034801) (lf 12348489740) (lf 8658034801) (lf 8658034801))) (node (node (lf 88859811084653856798556166) (lf 1135020368882270286) (lf 8117513259410799607882) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 8855419025868775440412) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040960235) (lf 9150512914241415659596) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 747678906030800916) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3309941) (lf 12348522552) (lf 1122313)) (node (lf 64325255864341) (lf 9150503874056812068880) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972369429) (lf 102266661453876) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028021) (lf 1004421475568648234) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 8117540261217354580006) (lf 14161191059)) (node (lf 33539064487979) (lf 1116992771199516696) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 136353804124246) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 6272640657369000624136) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 900827139535339566) (lf 990899676335603772) (lf 85837127663781805736280076)) (node (lf 918844288368394372) (lf 136349911810076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 8855301948771138011194) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 990883183660941324) (lf 3219847) (lf 3219847))) (node (node (lf 1333122668064743432) (lf 9663873040) (lf 1062968266563846232) (lf 1333122668064743432)) (node (lf 59928551710733) (lf 16107044904) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 9298239990318203011150) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 8117396136133673811988) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3383707) (lf 852028) (lf 1138699)) (node (lf 65424633258023) (lf 10469212184) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 12214501430) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 122609640030278) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 107214061027368) (lf 7231952437086679138354) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 927851479636181016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 9150404814656219037748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 882780298319200264) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826977) (lf 107214598209590) (lf 129749620686908) (lf 1826977)) (node (lf 4899528713) (lf 8855274910680699322396) (lf 4899528713) (lf 4899528713)) (node (lf 7852597349) (lf 927847081992372288) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 972885277557686284) (lf 3293461) (lf 3293461))) (node (node (lf 61026049810447) (lf 8855139796094808195088) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960038027460) (lf 927841584031383592) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449960527) (lf 14966390792) (lf 7449960527) (lf 7449960527)) (node (lf 3195211) (lf 8707745989688981749780) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p39623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe296cc2cb056a0b1c56a52d7a5ae22c4164890ca5af0b2c16388be9d5723644868eab12113ade7828eaf02a63afa606c199181a3aae1818f569d4b3aac75b815702b23a9275bcebd02a63ab2755ceb71d56055478152d580ae4b4e01f8072a5a3081c0f85163a002469c22f919ea1bb408c8d5846923ad435e19f803d01ee4a641aa44538c7e114a610cc2125a13d567aa8b5e9f8f150c34384a09f7b3f1c86e846921ad3eee7f9917108d2458a229c0e908a52be63a6925d19ca15e2573caf906062b9a48fc91f133a0b144694f578e92153c93383349eab32a41818c9685f70c8c17d4d3f9a7e3ef416f8fba9a7f03c40a98ae71eae0b7c7aa436587ea0d92610cc21058a0abc6014c2198420acc69f52d195be2a8c1568af8a59f037c22a52cd8036008c03952cb99ca4afa964c03f02024b1e00f8072a58b117c2348e4f072a3912961c54309994b06125802f03ce050417e52bf80ae074295ec5410a86113a672c59b0b321cca117c1b3045d337e66f843f19c94aee1a580df08a53cd62308fed02b23cd295cd2b902b23cd47998459072a3cda95ccfe71fda0e5422c8fee9e4b1b4417d4f219e423c8c22f8f249e4311c42328f20a56f4adc7d784611f654ade23d84692155490e2dc81b1248549763a6925ca56b1d3c19e52b38696114a958cad7055a2baa036c593009616ac03692af908e1dae416876aa3e31cb439591f0a55b244446382c513313e4614f811700f13e1e7c3840b1f21462e8c5840b23294aae0538204a553069c29a92a485fb0c8c17e52a786461b4417e52a5827205aa951c5cf012607d2901ccff07d9468e2c085aaa30b184c307857886a30cfc1a843ed836202140f2437b86f6468c1c1918486f70e341bd91b687b70fb41ed8f8107ae3e6a1edc3ed07b60f547c143db87b60fb67c78f8d07da3df2689c3e907ca0f4c8c84cffa42e1dba569d20315a6344c67b82c919fd344e15782b71a252b4e9018ad315860ac456252a18e421c5c35e529f87ba0f648d4529b80764a6a94ec1b10112079294dc58506ad1eae1f885850b720cfc0d88085007607943d583568fdb20b43f6477f905a1dfa94cc7ef0f031f5c3c04f299e463ca42338f0ea52f159c2b486dca52b157c2b086dca5271c8c3928412a52303d40ae528f8e4e1c8c39081c50542062410a41c78e4e1c8c0e38214a51b12ec2a7528b8e9e1c12944c73d06654a1e19f83e30b0a0d4a942c08524954a0e2c186e30bb54a06936874b0e651eee43787baa4ff02dc067527d81d2115a140c31d05011da63b487e6a4f7129c2588b0ca4c70c649315279806e0d4a93bc13b026e0f0a93ac5430bee00bc09a8190a4e710e42138a58a4e31f643d8c87f0f6105f60be818d019d49be418878f90ee1e3a936c6cd0d9615e20e7c1b5039d49ae36785330e0949a62fe81bd0409106e2a280c10835499e3ef8835906e20d2932c31d055a498e0d28336a4c31b2409982eaa4bf0c8c36c925d8c0a1cca92dc54106461b6c39952598c7e03a4123416f8c5e15e433e866a82db05b40bb816ea487156c92185da9a730b141598d38a4af165c0288370a4ab023c2b6856b0ace07dc09e802e8ed321c43b446bf8da21cca35dc6bf0e321aea929c74d0dfd4946092924f902e21fc3c1524d8dc20fcc2ed524b80660fac063809ca493001c3f252478b7248c2922c55b24872124437883aa48316dc2eb523f8b72175a91ec3530bb648ee3f4884d90c2213291cc6e30ca948ce30d85a88f5748cc3d552378d16046c14e5235870e45223fec7fd246721bc3f252318c36175a917c01d002a01da916c587007a11fc1ab522b8c7a1b6c124522988d6035407c52278d16046c24f5225833605d42a7879710fe20ba911c7fd10de1dba910c10d0ce604a4351921d8f1220dc43541078b8a15e401481f482071b3c280407d820e005c081407b80fa004c03d400987a200222eec349243917662ee85530bb1487e90880fea43b173c04983c4a4331b6417c521181b603640c8520f8b561e8e90c87a28e13151420dc61508350d7e1a3835e8e0f1c1c38b8708a3ff06e413491fe80130024001920e882f151420b47f9905a1fe23f8c86f0ff91d6e1a38364800f1d6c3f84005800e001412b9210a4371fc490cc86f107d48261a39208a42f21bc3d5480d8fe61ffa3b1c7631019485600480012427164c1b7484187f60d923afc75f1081484616f862b04611fce3af87f2a41f16dc1d5520d868e0d8a905c5db0ffa21bc42452098b1a0d923dec86f0f451eb63de88610f5917de08a8119005d17ce2fb855f0be5481e08b8113005d4816367813b0a010cd618c83348cdf099406e82468cd319bc2b08668a407480c90282c305562b52902d2031a7e0aa457c5203857a0a9415d8adea40312f425d84a71651324e9008301192614246485201994214246525141a28211642369124a283449c2309140a3ff037431a8246a3fb05e40c0816aa3f704dc09d83c6a3f31c7438d8349083547de8fb913d07e2448a8fbc3df07b244b28fac57f0d2e193a8f9c71f0e3a47c60b08163032147be0bd818302d547b623c8461228947ae8f591ed23de420a8f5d1eb04ba093c82e51ef84a6413a8f6d05f23d741c412b904ca23b446c30d911ca3d310e452751e7886629528f2d1e523ce00cc79651e79d66479601a80391d4d) (ReplayFast.packedGroup 6 0x57a9a0c72904294cfe39182fc85db1b14176533da4b20bea99dc5c503e14ce62c6920ca66f0cd499ac6ef10ba1f6a273c75f10950e9636483a509cd19de19992d702511806903829e845f1b6c282415f8d8a04bc18d85230e76066c41788310f9a1e3c42e82ed05d605740af86ef0dda488404285b90c56034c04b85d71092485c3dd879f03c608bc33b86010f41090636a813d04820bfa999c1450a051e563ca887aa66304cc273532f80ae073a996c58b06b94cae0868128a6531cf419a53278276140a992c183019d4c8e098851726431b0c273531f875e140a98ec3b301294c6e1d7841aa617051436d8502a5db03c40ae482788321ca4250478b8f16209a975c60b0c494b863a48334a5b3106c111485b8fc2216a96bc7890fbd4b4609886c325c94b2e301820490fb217443e52c18a9e1bbc95cc85d10614aae3d0882ea53f022c0498416a537014c02a8190a51b05d441e52898c12106293cc587261549963048624a4bb1cec926c5230a9d48f6074863f0491488637685830ddd34fe16e8d3e9843308495c4af9836a2be2909c1b92581458e19f923c9f2319cc975469d89761a7279ac3251f21308623d8f3480db0e0c036491f836a4b2a443c4b724412216869916291071d049464107836e041a440c583249921fe2a092ec90ef0c9c970487587be4a7a438c3f1253521be366925c90cf4b5c48f4861836a4b421b2c34906c9216618f92aa906f4b64610482d86324a22412c33f24f11f8e1a09212888b1d24932433786320cda101c31f040507960d881e483c706c40f1436b86820daa1b8c34106e10a0e18e8282838306bc0e041bf835e06fa102c31f04090eae1a183aa84030c7c1004231836608c2199c31906650cc618c8330865f0c641974353867e0d4a1a7c33f069d0d5e19f8356868b0d14222436d86820db21b7c34106dd1e6e3f1879a8fc31f8c3f047cb8fc61f2a3c5c7e30f1505d641b81748f2720dc3c947d7906e20923c4c8370f1100463eb80108ef31f5c3bc476d8fae1db23dfc7d70f7d201e41688068eef20b43bb47b790b21eda3d4c8590f51205643388148f83219c3e0481b90ce206a42ec87710e9208e43b8822902721dc40947a190fe1e823b2c87f0ec9208643f8820902f21fc40b47cd90fe1f323e1c87f0f85215642a885c9057215441547d390aa1f4a414c86110512016430880490032184400477390c21dca401c87110051e7e437879e8eb321bc3ac480990de202238ac8870e2921f64408714907b221438a483b91061c523d0c87d0e29156e41e855a8f3f20ec2ad41758f3e05d23cec79d02e91e6e3d081748f2f1e6c0ba47658f2e05d2008c76500211d863b080108ebb1d7400847598eb2004298cc407078d4c26021875a85d70c6c17542ed86360bb21d4c34307510eb61a183ac888f0d1422352fb836e4c22420c3471081040e2a08102a5c7069497d52cf86464b8a1b1c34706c54ad619092b4a57f06d495f4f2586463c9294ec34b259d498e3a49262838f16f494e40bd817a071a93bc34924ed49f631f927ca45b0cfc916522b837248aa930c31b24c1495e1a09256a4330c8c90c52058a66481210ac327042907be0db81ee83e706dc0f941f1836e07c21b0c34706c113f62a084fc86bb0d1c1ae43c986920f221e1c34907850f061a483c08cdf06e433744158a8a1052209c545082510662a2841885370c9414d429f864a0a7a150c3250541113e1a5844e85ff0c8c17f42f986460be217bc32305ed07460da81d0839b06d40e641d3836a074a0fac1b703e9090e0dc8242848f06e412344578696115a228c34b08a1072e0da81ca8947150c25144a18a86128224fc543093d0a661928298853b0c9414e424b8372092a122c1b9048909260dc824883ef06dc0fb43c586920f121e3c349078d11561a584548937150c24d449d8a86127219ec321067914162a085048a03150428044ff8a8213fa281c5410a0547ee1a491faa57b0d2c95e52a3836e4a8a913c543244d49660dc9258a46f0c9491b53178086482298ac125262720cc3c3c8670f0d4c4627681908f331e640ba530f8a363d5a986c03d06a91e9e43387a6903b20dc40e47c590ce1f12760c13902c93ac676081531d614c2e32983550fda217a7e0c0d321ad3ef67e08fbca613082404581f2a60f1dfc42f53058b361ada420c58b10814c0e2ef85e50af1040e0a18102a60306e436886cb04954bfe05e80b9005d49be93792da86ab0cfc1aa52fd8ad6008c0e752fb8e92153a939c43124e54be62138ccea5e71d2425e851d01e24b6c93792f2a5ef4b7c31250d3a1a6117423b84731fed4ac618192f4a1a7434c23584671ff1434e808847f232d34de69b90d315320abc5fd50d3858a4ac27e1c6cf0a661c0a69bcaeb1a6e0acc60a44538696114a7e0cfc11f8611fc8694fc188d6119c7e052f58a3a3d5a979c19906064bc6097815ca5df11ac8cc519b88fe11ac8cd52ed828602c40c852eb8e824b9c21f8821104621fc43b882f10324a340b88490a5d31d0425d851d25b6066c41c815d0f2b1f8c3ca4f57834a3d5a973c1330d924b9621f84e4a5c71b4417c52e183d20be295bd2b721123ea4232908c86c701041b152df8c0e18142bc469d8e824a3434e92dd906621964338864a5b7066c28e854ea5b34b6496d8a9705622a5296dc2c9056e)) (q (ReplayFast.packedGroup 6 0x1e0476594cb84c2054c91454c98d9e13f2a63c4fd09ae0f746e154c589ae370aa61c0431d4953062e285f0a97f081c9e354bd8b860f12a5dc041006252d476c8edb0afe5292a5cc1f30ace073aa5bc5cf078d52d60208edca4630fac91854b38ef2214ca2754b1810e0f7c04e54af89a652a43a88732a95b14dc09d853ea95704ec28254a989a619fc26554a78e96134aa27c5b70c36513aa4fc0870b6e527aa52c77f1d9548e62c9838300960dba406c593070620323bfc2612472054c42f877f2451528e3688700a77716549dd54a18b260e0c2d55233872648caa4fc3df075552761428246a937198c38054998122024c17e53f78d164fda905c0870b6e0f7c90583aaa78309a49e0549781ae18b42235495a89220f2a49c5890cd9524662f8c6106062d22a47c00f046152362e185f4a9171ac4334486d8fc221b2427c855109d52263a1869f10da1f8419b54878e860cdaa42c3111931520e27483c2a903037c080547f8abe51f62b78664a45b1fb4916523988d618a491c547b8ac215bc2fa54798d2e194a3c5c78b025151de1938321044d22062dc8880a8eb135c1d65473870e0d4a406c04b101951c62c9861b06fa16a2a37c06b255e16a240fc79b103e2952a36c40b07552036205836e8013102c004880d2429511640088429c6b38d4a0c817d288951ae2c985a8a8d315f42c9837d0c3616a427385d6a8cf20341d547af87da1ebc3bb8b74a8cb18cc95954638ace17d23cbc7c50f2d51862ae85670be1517e06e824aa8bb4874092545b8b121bf4332541da83a2f927e0c47f1f81199e2b78666a8b3004c00f8104a8af0c8c19283270396007c125856903995156042809ca8a70c8c19394518b9e024c0fb544f87a2175aa26c5b90f3d512e2de83aa8fef004c3ad47638ec61fda53bca77096227b2a24c0af02e9511e2c5875aa88b0c9c190821ea497021c925544389d214daa20c69508ee194aa1fc153169d50f61858c88a8771f243c48124a87318cc332543781d218fc12545ed8b8617b21b0c04106c150d66c582b71a7950ce3db879ca60f0c8c193933a81ef03dc9838652a86318d41224d078606341aa17d34f01412dd604280a087db0b7c2dc83ec96cf2da45b3830516e950b62c583fb06b950ae1c1859300960dc2a14c58d06c5509e31680d70689509606f8104a8471634a10c39506c5507e319929ca83b507415682b31589507654982af17cd506e192832105a950661928327280f015c0e54a55896e501a528ca550872109c5284a5594aa10a46ce53498c7a4d22a0bc6c50ddd50560d3816aa827051436d8500a7571cec9d55411816202cc017540f825e1b14175540d8d120a82a05c67902220a0aa04c30b1929501e0868673092150163e287cea80708aca00c64304e94ffe2138ab4a7fb148c62147cb8f9620e29f2d207005e08d414e4db39b6610d42138d9ea3c710d42108bac9733109c5cc4b03894a130426284af09362c0a34dc2b7021619d414146998d36454434c91e28d371a5434d91549b5f4f9459284b9160d2ca65948daea7f7055c0ac8f36a7f34fe4673850f16c14fe6286852316b52ca62618b28a7ef046c25153f58a1a2a3a9f9c1a1025136be9f98daf098a2c0a9f9c4af09622c1a9f8c1a126552ca626084ad16514fbe339869e9903042c0868c80a7db04d40b251cb87b621d48c883f12395038e07380e303214fae2ea8ceca7d3147c290850b17814f9e0b592a5026e07d26d4c4c3097a36a29f2c4c109762c029f1c03f02014f8628f85210a322eea9efc74526ad4f7655b851d14fd29a6219841d14d14f6e191813903214f6605f9288a7af04e417e53d582760ed428153d39bb210a453953d18a3612f47ab4db39b6610846ee537583e618349ba4a79a7a229e42148ddca7a310e42138a68a79f18540608418a7934f24674531d81764c729d3c111274d4f3608e8190a797010c08253c9887228aa9e3c5c503e54b860d292e0a6631b2499853c5883a10cc2168a50a78704e479253c18c6a19aa9dfc1310a2a4a42999d3a5028a4ccc17e53bd83064bec17e53bb809207029dcc0ef032a05729dbc7890f914ed6390922b05394ece0898298a76304340ba5261845a49829d6c51b03424eb29d7c11b09411ece375885d0f654eb625e93ab8a9e4ae437647158f961c529d4c34b069213fa9d3c67905014e961db81430a054e8e9cf8128a74304fc0c8539f8f0e1e5a9cec13109c94e6e0c18502a7331d7c2ad53978fe61dc29cac03b27270d4c9c8c09d271f1de43f7538d8ebe1f9a9c5c74d26e14e1e0b691ef02d64e1c0675389897a4b8a9c3c03f00de4d929c2c0b725114e0e9088104a6970c8c9a55381807e4a6c017537f807e4df694d8072a6f74ae42a7537980820d7a9bbc7870fba0cda9bac5cf082d4dce3a685e926d14c7e367931ea6af066c25e80f126ae4b6a9b8c60926df17a4312536d807e04129b5c55f0ade19aa999c1f303de173c99953698e0a1c8c3125367904620c2176c12f05d94d9609a8137005d0bb618582eca6c7042c0945361827605aa9afcfc302d24d7631992baa6b706441488214a6b304e49535357a62604aa9aac58d0cd54d4e38c87210e094d462ed934f8ef2214a9a6c6830e654d2e36a82fb269318e439953478c06080a9a2c1a925494d0e36c82fca6530c44994415f8616) (q (ReplayFast.packedGroup 6 0x50846fe8e290066102c025875d0fe648e2055c411031e05fc2a085451ca202aca738e49021e110c26f8395019e122c73f8e030816031c530850914c9122e2088e5101563924087844309be122c23184da89bf150c26544db831e05fc1ca8e87019e3824246c40b018e298a245c4111ca202ac72484d7021e110c392818f02fe15042a294b51baa100c2c59421019e10a45374443a9ce1c7439586b50a8e150474f8e9308c63a0a087ce5108223924a7394dd0a8615040878e9f1d3211646f1410f9caa1a5474984631c0902ae72884111ce202ac72483ef007639542c08087021e0fbc01d846128ea1ff41ab410f9caa1604a738e9908f20d5c73f87e50fe251b2055ce51082237bc73883ef007639542c0833f29ce12942a085450aae02ac6fc8e891d32021c23c83570fca1fbc3f5877910aa110c7018e7f06f2043c026804f07fe102c6dd8b0b09be14342a5876523ea1e0c094410fa9ce39fc0038e89010e3a642ac85570aaa1d641b887e301a2043c1d38b108887539c06383ef08f200ec2c083570fde1de404d81591cd902ae7288e7107de395473d80ab1c020e340c7817f018e0ffc067839b149d02ae2088e7b1d2237dc7288def1ce20fbc01d8e550b0211841ab87eb10aa1f9440480070ab2155c2aa833f1cc61b1c26d8e7d06f254dc2ff94bb0886122c24680ab0a1a193c349883d0a9605d2a5dc5570aaa52ea1b4c44306d21d62a9bce7d00be37dc252854506d60dbc246804d07fe2c2c2a58e69a73e048a731c3ef0076160423083570fd621543f787790fca20242a08545292e111c731800f01a239a41ff8dba9cd300fca9c86971cd20994a9b4b11810e12942a0805f007e54e4348869707fe2c44093840b0f06205c24955398ca60934a9bc0ff029210a404d4e7b9ca239c423083ef007639542c083570fca135c3f88087075239ce2058e469ce3539c7398e7507ba135c73985410a8a39c41ff840b1b7537be72884111caa1c7439586b51bde39cc73d8e770d2a11bca9a84d729ce39d2a9ac5411bd137be39584110e3a1ad47288e551cb237bc34a8e4eaa6700fca91c05700f1378e26b84af1bc537be6f78e911d3e11b4a7385411d323a0e26b8de89bdf1c9438e854108f237a428687031bdd26ae06e824889b3150c1b984d088233954208952309b239e41ff83d9007639542c094e51d2a021c1a185430a821514a998dc11b8636dc4d5835708861f943ac83691d0554ce1ec94e51d2a150c2a08cc1087e32fa26cd523010e0f741ff95330b0200ec26c838706a61fbc3bc851d014113661ee84d8aa670f74a72872502fe061c2a08e7509ae52d428e816b174154962e285eeaa4753947448e8d1ce60fbc23083ff09b305fc0c385411b86143c0b58b9c8823539420884d92a4a3a6c74a95231d3612f42538e830a8615142058b1aaa47150c2a295231d055496a7295250a8e3a4aa92ce0508b2393a702c4d70a8215146ea854708163a0226cce8b0a8e3a32208d4e5031e150c0bf85452846033c7028df71d123a347008e7d2a66031c26d84d90a12298453685490a96103c208848b091a4a32702c18f02fe508c06794e50a8a54d474a8e052a4a3a0aa9ac18f02fe508c06794e50a8a54cc26b8e031cfe031c205850914c154ce0bf81870a8254cc0b58b5aaa67150428e8cd4aa63135ca4b552f8c6a03741348248aa5b0fe4a6d4dad884e36b2a95c4c50a8612c46f3552982fe061c2a0931729c5549e25e8dd2aa4b031c2058a6314c1548e244840b1ba55486028859706dd547e3168344aa3b4af42b0875aaa37150c1ca84ca94c7150c2a0854514c610fc53255198342545e3a0854f25ba1a8aa8ac10d034212c439d9513a62a153aa31c55d28c55446063840b14c9543e0bf81870a8203b40aa816709ae11945da550d87f6542e2c59308aa130f641ab5507802e11426f5c5411776143c6f555058a821514a81c0930b9e0f22a80c635049153fe1fa94f6a9fb031c4fe54fb8dbe14eaa7cc0c708162792a7bc5410a8a0f0c1e080150abe1d6aa7ac41d084e2c4a056cb0b08622c72055c0ab015a1d62a79c5430a82537aa78c3ef06ad2cae06e810495132a242878523165553be55d850d158153b60bf818702d54d1e0579346a9d7374c2148a6c8ee7536c31247618ee61d82422c855108953a614282d4a9cf150c2a094e09c3b11fc2348e1d1c2a539631992bca9c7059429c54e181be1142a6fc34b24f9537634792c2a9b715042a294d98b860f02a6bc673021a1d0c16483370fba1e1c40d88650252124c1c186a2a9ab14345da53f58db6051417e4ae386220c2c57153378e7a1b0c99b51e38a36191444192dd0d3d2e668f18b9917252a269fa8a88a9a71d4435e46bf8e9a1afaa68d38d0b51531e07192b2a64b05dc9924a77898a29daa20c57f288151d604383dd28e952962ab84468efb01043be8edc901f15bc0fa477da98e1df41e58041006218a423594a507ee0fec06a8ed11dae021c0aa84d7088e203c40587791002026c21483a8a94b010476d80410062160ca5294c6a99f504c1e4477d8efa531aa66c7510d6a532e3948624a98f01040218eb2a9770d140068370a96b10f428394c68efb01040188015297652d4a668ed1010e533c76594cb0efa1dcc1e980a0a99f01040a98ecaa99b11ac31480d50b860f1c26a8447101e) (ReplayFast.packedGroup 6 0x1d049f7476b87a2102c6de46919d22541473044dd86f24c321b4c5430a82541ca8e41b19c8e0d040bf81870a82151434884dd29ca1dcc70b8e93015600e4076848d10a2059c74d815510e21dac5818e8b2a0a0f0ca6d8e5f00fe3a740d883f301422e845cd83690edd2c0e26b83dd174121c60558e9b02aa1cbc38e85452a1e2e9c74583f70c4a109c5db48518e5e1c742a294ff2a520fec74588511d391dce26e94e51c8e1cbc38e85450a8e1dcc70a8e95015653fca9483fb091a3a2474b88518c4a102c30d8dd68ee71dcc07687aa8ee7391c26e854709121dcc2a18545067e123442883fb1ba621c42138de490a30cfc24685470a8605fc0c38e1902ce2ecc0a98e6e8ee754a442885430a8a36e4397871d0816109c74687731b9521462a18545083a332a3b5c5430a822e7c2858bbc89bb1eac3b586911c8e13744288397175212342c0803d06aa1f9c3af84d91606169c2a28de9884e32ba581d4f30e562c0a5d4ce470d2221443b5848d09ba160401e83550fca202471c80d329ca392c244951e90a31a44727476b8ed6539473a476b8ed6391c3488e770912123426e8543072e368a3b5c0ab1c211a465d48e4510a2391c397871d0a8a37a41c1804b0f56123401a86910ba615f431294710c36211c6eb876b085201aa348c7ab1bd2508c428848d01da391c0c7817f030e033c6fb840b1bde53fca7b816707ee386c3488ea09bdf37bc7094df78a8a29840638e0c9be730dc2138c3e9bdf031c5084851975237bc6f980ab10a2383a6f9cba9091a05fc0c380ed02ca063c7228e411c1a508c0a98dff019e53f26f7c1db1c8a37a6a118dfe975337bc5d487ab1c8e0de42c0848d007a03541aa87ef0f023904706825b1bd137be4288e3c9bd3054c07c4b3b884e2cea6f1c56f0bdd29c66eb842914e1375626b94a528e91a460aa94fc874f0fec1d3448d891a1a44722847f1cb11a463488ba9a9ca392a348c48d08d23912246c48d0ac2163495e8e5908d6392a246c48d28420d8c9628e4f1c9611dca728e58891b391c0c7854302fe15042a28dd529fe12342288017108221c40678dff1c1a39245d48e56891b03b48f294ff091a380c6fd846b1c1254a41fd86911c0d1236a7f818f02fe3834724848d1c9537566ea8e5108ca392a6ead4e51ca211f472c4dbb8c4a2ea6063840b0c36299a246c0cf09192dd6a958b249623108461d4a6f872a2996020952294c70b3c26648718e5e1c7431247bd8f7a1d9a428c6b125851db63b687fa8ffb11841ea94c48f5702ac706479f8b4e16dc9cc4559907e169a26ec38106f239da221c00724ad0fc60d8857d28990d5e96b8332867f382c055c0ab2a0a0cfca6d83f71c3e110c71b83570a8215142e183c9003a01fc00a94db07ee0f2ca968e5507e217fc3f7877909ba026c0a485410a8a170c1e48517804a005408044dd818a1562245c42919a10fc61e58e791cd605645ba87790fde0f2c72a84dd09150d5ea6d83f7079654b472a818f02fe061c02f80cf06ae1de43f785ff1cf2031c735816b02b227c21abc0c729b60f2ca2a433f9c3e395c0558e5506ae394419f85471c9d0cfe72a95051c6e0d5c728833f1c8a16e42be923110a21ddc942879e867f0fcc2dc80850afa0cfc01d87fd1cb2539c725846110e21eac3f287ef0fd20b744048779109a54bc05085db1c72145ca4b4357aa0a38dca7f8e4507e200ec2be94730b7202141f8803b06ad22069c683528ffb0cfc23c8881247621c23cfd51b1bfd1b1e06b82308b77102ca9043578a821b1a055c3571cae392472a857d01561b7c739920a815702ac1ab8e571caa15f42dd8e49010e0f7c2a0853b029252cc050475d807e4b1c08246c78fde1fa43bc884d0142176c349c14929f506fe2ca804903b206fa348c57d1c02513c42488510fe21ddca4f8429296116ee7248e570b7639522ffc58128e516ee723800986fa00222acc0731bfd0d5e0558e1f2a1a3954221835709bb16047224443807639121abc0ab1c3e0d5c3f78e550ef21374a8694e70885137e2e281f489bb150437e84dd0a760f2c0a480a1010e39221abd50d29ce39141ab84dd0796122a26ec5410dfa14da245ce5528e639121abc35709163a242338e908917395438e85430e560f6424583530d6a0dcc265435787ca0d5a26cc5931c8d110e2a28e451cb2392c72485810076119c04383d92a1233243f787790885122e1ec84dd06a6136424544dd87b20e2c1a944db97a2123e0d28749066e499c971448b9cee3a2c74f8e9308ce5422221c429013910469c78352874f05fc0c3854129c5043e25785a6815739540bf8187082202ac7188e2b02ce043c2218e291c6638c471384790afe00eca7887e50fe20f74043817f030e059c25283a708160ea21d3c4db08f215fc01d94f10fd621543f28007068637cc2a1854109ae1374716834b24fa38840d9862b09161a44349879f0b760e9c41e881d09be123c2488379009e0dba26fc5430a8a143c5d444db8b2638a2245c62b0c9e1b9471244439c6638c471384791caa1c7439585411c5e1ad434a84431bd1043e7198e550e3a1cac0878e2f0d6a1a5423795350887143c5dc410f821e38b426b84431c5215042a2837d0816366a221c18f02fe15042a283951c5237f40679510821f0d1c04383430a86150493e8e21257a11440d9856101a2)))) (q (q (ReplayFast.packedGroup 6 0x56b49fb4fffa02e116c7ff55b38e621cbc9088100ab630c4c5a755af81e6192ca2e55ad8c7e0a82ad5c34b093556a60dc834b0c7e15e2ad3c4bb2a862ada45ac8b3116a15e2ad2c95312aa15e2ad1c93f128215e2ad0c2370539028e15880a2ab3f098485b559d84b24152acdc4bd034203c498a92daab33167c2d28bde825703cc2d0873f097e192c0955597a75a2aa4352cab701ea29fa350c6a50e1a1a82acac13b08a9564e2978502ab23193407a8482ab1f192c3238c42ab1b06f47de558b8a32146c66355899446108450f55578942555c24d5587811607caac2d2b30a0934966e8864b1a49560e9db8280ab0314140c084a2aaff03cc59e557d8dda1e563ca815c8cef043433b557b8c9a31c2abcc6470c8a2fbaa0bc41d085a35aa9bdd37b282d55de1879266aae755cc2168421197555d6aba82c9057a2aa2abacaaf05863182ab9ccaf083a32b2ab8c1a11c5219143878f90aadf14d438247618a664c9a050c76101415176a2e869eaadb025c5a8556b846648daab4c11b054139be2198e6eaacf04442484bb7aace2edc5b9556781de03c46984bb781e62eda9d6d567275a2d22ab3c0ef01e231a2ab1c4392ac5559616886b6aac7109c51155618e823112a15cfb52ac242fa3b6c04b28561db4035556184b24162aafc375211d557639d851b0a9d556e21f84909aaf0b241578d56aab3148c1889266aaaf045422a4e03804a04dc701555584663c92aa9c2331e4a55460c082a0aa9f042c7074ddd8a0613f409f92b29b9f377420e8dceaa9b4b5c466554b8ce6124aaa4c10b024937962588de4a7ab012c9ea946aaa8f484408e55458cea0adc3515543897a131466c539fa73e04921abc19f01de0c341ab8126aa8303940c851f7a43a04a21ebd1f71ee23d9c1eb8f689e3b3cac78e83df1d5d54fe0a2813d08a954f626287412a7704a490e869eaa73046c14f5537803e01d2a9ac7c3050554c60718454aa5710746195529a6ae33229efcaa927be31a2a8fc3950b1d526e391871b293504ae352886b0f12049e0958171024d54760b9815caa2310145ea4df1965a12c46f8550f9a5210a451d55098e8619daa83d50718e233f415b8ad0aa0f541c16182ab15b9541e6ab82a9165953f65098427141d53ee2138c18a9ef0b2c57b54f180b6074284fcaa1183e0abc6004677833e19da739ce732165414e84f8fab04b2414aa71c0550945536e98f909107ca3d42a6bc52f0dfd52eea5d8b2d097a37b26c0cd79083a3602a68c4211b0151c635882da8f47016ca3845a98b2a06fc3d185a894cf299c20e8a5ca98b04340858d54a977131425d8b229b5f191c9f74da99b5236ba5e1cbc30a3a37b2a5ac7870f8a2194707812504b21a7aa59c76700d552960f99497802a007403c54798d62163aa3ac05700aa0a82a39c2bb17a11fe61618bca8f4b1e943fc9256a8e30a2c0e8546d8f8a502aa27ccb70592326aa26c2b705962f32a24c0f3024949469288492a81f03741235409979a2f8415b8a90a4cf4b8c9338e78a7ab4abc03551e18d2e47829ddc6c925554ebe6348cdb0c8e33629d6c0f316ad4e8635884d2a7332a442588bda814719d4351409f8146000c04f538d84ca05923b4c0370ed14e262148ccc8ed301ac3b48824a70f04e417d5333884e327a42bc86510ad3266999830f06023262999cc89061232aa994cbd117c60c145e7531f87c60fac7a1530d860a3272968c64d0c9633b2962c0e1048d4af601b838d009206fc3dec7bd00d549f60d38164a4d318ac0698230a47353441a9523382a62d72918cbe316620c445e8520b803a07ca902c08f03e547d6a048ceaa2c716148b14e638d06398a8f1c57f28f1202e230880aa3a315f491951c58966535a714c7371c511dfe2c1877ea31315f49184f918e764eb278ac6db26653c362578f90923f506448f48cb8336232a784c03b2a1113762c084dc8d7f0c8c35f4ea18afa513a74dc31f289136a62628da8874b04cc1d24e958a2a4b42746c31f24d13a260ec93ba9d070c2ca074e7f8a624f5273ec199265139ee297931e90ef1b6443b4e798e920cc273bc541240939d61be8387210939ce1c7837d212d39c649f8421126d39be2148c2e9cdb02142dc81e29cd713a41e34e638aee15d4730c5f7094138de28493889c63069c9c34e2f876602ec20a4e2d8d164eba715c63504ce19aa714c4bb23c5383e33a828094a3383c5284e27a38a476c26b91d09c4b04ec2804e2184be3b7270fc7290e46190496f4e158da638521bdc37b1e260dd47864e19830205e40b34e158276112429885009c23171c1e44e0f886e10d42108a669c1714c422a4a59885a10dc2108a589c1310dc21a842d14b9381e25c84c3163138167d8825520a9380e08281669bf3069c05981909bef37e47018df706fa3c42701ce031bf30e246fc4e039bee3c22700c2cf039937f650c8dfb8852319a6fcc39306fe46226fbc38706ea3c526f7c26502d1372e9a48248919b067c09248cb8a1e153a414c8cb119a15e23b9c4af0ee5202e1ea84d72a6214b4414880a96d312f428e901a95e32da46e58d0f01de2bc26e5c0f501e22b125b4ca8316d203cc5c44db9887e14548094263845a098a5dec60d0af12ece31a86649753024427883c6973f1c6c39186fe97371d2c35a4b038a824e82438c1a724fd21460d4833c8ee7) (q (ReplayFast.packedGroup 6 0x253a489c66312252be639887230e5e1ca497e8af896c72e545b1958d16ed5a3e391871b0e02526c489c65b25bd241e489891d0976235e489890b11ae4ac4483568d9eae2f42b45c4d30cbe56f26b4c7230e364ad49d0870095fb35a41628afcad1300ac0dc92cf028d5a1e6158c27884e309a6cec431083a3672b42c4c109862a8ab41cc25086230aab40c65f173530a661684bb185159fe1078221039a0b3495a567d9bee107e6158c27083e3092b3dcffd07123afa825d04b03b240a277fd67b1e0a0e1c77f567b87260e248b049c1a402270256dc2b115b559e62be90b2ac931c6c3949648939312c458c49c1939212bc4e05633837258cab3bc03d08fe49e2b3ac63f2c614d462dc808526a2027286cc40b21b159ce84d8ed90ecf012c0358767000e0db4b38c40b21492f1e391871b0e02526c5e3566f8cc6163a645cc8b193559b6391871b0e09215e42b8431086a35a2b35c7b1268d59a62878dc299172d441818c8aaccf1c8c06793250162585417e55bb81f656ea69dc2b71a7559967b883d32279598e1c3837d2241517615b945cacc30c0c64653118e621cbc08d931127ed21b63a1886d066d597e398872f2c17038c2285531ac162d72a27c7310e5e54c24c3d44f156122fe45f8986acbb404c2338ffa9adf53446b5cd6b1add534621a94d0acb71d1c19b499d884e364245fc99d059222faac0d5810999350e6a384271a855606ac08538acb303740804d6b884e35aab2bd5d92cae06e45de565784765762100c2830f8e0802b2ac5351af34c94a0a4b6981e22da242bcd79085a35ba30fc8570c3d594e381826b02d959460c08094ac731d0c19b83350592590cb1c564f8e8e187ab26c71b0e52592e32f86b69bcf379c2588b24ac93197c35c5647875e1052b05c3031929576696795d91e49476eb0591daac8b05e40c480ceac870c0c5565639950a10d4545516ba2d60f841e79158a2d745ac1e6915e87330d1c1cc54358e4604f4b1482fe8f2b1e5437751cbac52092a6b3c24b04e92f1e32d9184970350d46e74a4d894a58e24c3c98711a51f063e0830506222e023e0cbc70606359a131c7c104c521d64fa8a4c87e7191425d851b27550f6e1ed91cb10ea0fcc1f79192ac8328d42108a30a5db10a46b5486d90da1a82926d23d27ed070602881c0a3ef04348fb93ee948314a497649f78e6e131492649f593ea27dc1858a40ac7f0b0c26295caac7b3f1c2bc563b8cb609d25c8c30706122e423e3c7b70f8d58e67308b28ac6f10fc80849f5860a0c444fa563590ba1ba2b19d629005d58c60748454949f4f1452c8a4eac1b08ccb0682faac5f1084535562d846e1902363c62b0d8d560639187292b01267645f82b11175261e4ce82af130d57d621a95f4a6f7148c9bd538d82724e3417d562b8cb608dc13756298e621cbc0709540ac4f134c83456258ada15cc30b4d639ac62e941828b7c9ac755641818d62ac47162c1cd4b2faab22cba6f8cdf1098a12bc593505b9f6e096482d56218c6a091ab0fc3492b9e357e05b841496e72dcc6888d5f060e2e32a1ac431084e36fa793cadd05622bda6abcd5728693c4e793839306fa3c4a793cf2706fe46da6aac6730cea3552b0ec1a503360684541561b8a1e14746d256199c5a2ca2b0bc025049134162ae8d04a2030954880511f9b1a2e341858d5ea1fb447c7eb825921f93516086810b1a893986ad58e6097070c04186830f170536066c08427086235ca682c55f0c2d2dceb0b8b7306063412b0bc30d06022dfaae7c56b2b9d39be2e383c4941f39bc507841d141958562e481f2ac2708b49d35611811e0642590c4af1641583e1198f252c1b060414e5417a82e35cc2108d68abf30adcafc560b8d2e4772b04c737098a147c2a756078592581aaf1d5e30f05581e25f882cac0b042415053bba776232ab01c50f02624892b00c34b28262752affc5c903e157f608686732b5f12fc16195aeabf7015408e55f98e6e065425f80f10c8a5172afbc0f117dd21f6361887cabeb109c57f55f389a61282adfc39507f94ba607892e8a96b042c33a94b492ef1474adf48bf917e0adc4bb4e0f9c1e1f243e188350f12218c441812508fa1a7aaf8c11b27ee183c3098729069656a48c281b505414efe18693be897312f425c8ab0abdf24e449b8578abdb4d645e755e9abd2502aaf5c1bd281557a69db93f2aa271ceca8955e7886e5622af2d3f50a7155de28d9576abc704c43b255e18ad215bc30b551d833e1d0c391871b28ba190c380482d81e2067c1888529105a1f743ef87870f265472a2ec10b0cea5172aefc2bb18e15776aee8b490606317aaeec30d06022d3208bc29d0536045c0e7520585f2481417d55dbaab22d5aaecc14103e5572e39d80ef0a4656fa11fc7230e5208fcae582a0abaf19d4a9e55d58c0a1c8c17d82fd037208ec0f9802925bd55f6294957cab4f1d04ae95543ab4e550c55f55d38216566aae8ce110801573e2b88616a52304bc1839290aa27068425e80f30a36544aae6d3130a9d572e0c082feab93068471455c78b7e17baae2c13904660beaae1c1b503720a6aae0d2dd0d4156fe0ca854f106620c43c3878f2a3b547409255bd8e461c6c38055bb8e621cbc0b080fd28220642adcc5bf0be12ef63088bbcab6f08ec17d55b596ba0c4467555ad8e6e191434f50178236) (ReplayFast.packedGroup 6 0x3ee2614c46708fe3eba59fcf43287e3ea2328d08315f2194442f87ed20e6161c1a74af9a1065a64233847f1fd9242e16782371ad1216e398872f0e5209d4908885b2b66131c16781612799241e39887230e5e597c59f80e3274a15dc01749039d5e10c448348af8cc6196caf884cc862b22bc18a96451d6e087439496810c16240c485829f106e4ac483496851851242e394968115ce38b45948f13130e41a2481c8af073d235e391871b04d61c02457c8af062a1884b4548af862a087431087290e621cbc9929645094a182c3038eb72c9a235c93e8df92b7a3bdc07682692d5a244c9588117123a22bc4858903106e547246bc3151d6e087499296450e461884252860b0e362be4573949b0e0a575428392b111ad2be639486210c16568414f949b15f13ade18a821d0c421c8c38d8eb70eda0b6275bc3150c16188410e96451d6e06d497e968e9d6f0b3c75b48d7921a235cb475025ad8e3b5a573c59903992a362478f57054620dc16282c72c1e2b9c5465005a98a04a26f2cde51646129c5934de5897a37927cecd3d05662bda6b4c2d90e52216c6b484cd262258c278ec26710b53bde1a596a507313bb611992ce9db748046f4ca9f098a31026b4c2d91a8b4fdc266485b85b255a4266431590b60c54b3f92b090b70c54b6982210c2a39b226dcde919690c5618a865f0e461c6c26d8700862b0c5476d81ab09b635a4b3682cd0e461c6c3808da90cb60a8c394927f1a8a55cc297955710b53b6eb3f964509b63ade391871b0e520b64380826705412ff654d8c17055e2ff23b3cbd115220b245f043159db60c54b6987292cfe088477581f91d6e3b2482087671e7d3bae10582209db70c54b6984db2cfe088430a8e6d20de3bac76d4e6d9cda2f7a775c1d520793adeb2696a28f7b00cc3de4eafaa5630ea736c42717ad33fe1e883eb07c63df2483c427185d0c5618a839e8f5f0fac1e88f8a862b136c391871b062a1db632f87008ecf4a1467f8e6c862b1294b3f93252c8a136cb36850705460dcc36f824d018a1c8c38d87292d82526c3808d450c86196c133826b120e3c948f28329042e06acaff80cf24fe1334058848707360d34251843d0eda1d9cb4d8eb11dee0c5475b8eeb1e3a3bb43d78eae862b0c541f58f4e9def186c77b8ce919ae2af45ae8f858e824d5a77bc1d91f3e48cc79c4eb1a1ae3b6a3b3d1e50ece37cc240881510663ac430d96729d6331145a0874125b51db61fa8e6e8ecf47943ba90810ece3ac43b68f9d02a640923b3cf8502a6401226dd5cf09b65b4c39487672daa5a04b3f96a31b523bdc1c99148ab9f136cb6987290ece5b54b408723264a3514b3f822104160bf4b5186152d0e322c77790c903b2446a26dc7292daa5a046a284daab771c8c38d96529a8b069cb229325019e49fc93e816b016a573cb1295ba89b70a8c26d81ab059a3512b1cc675037a0802a98c7230e5239849d295569a8b5b543b387292c8a49fc2508b2910b73c4c5828db3173235143a0959b1961136e15187670ba61c8c38d85f90e525914992967f0442082c17e8615016a033c0c982d90542099c381850709b65a6c6458f5529a21694a98963910b6593a26dd6872d0a136ab51d6452d455b766228c1f05922a82b6ac7672daa5b6eb2684d2adb33414adc56d5adaa0b4c3b384d2adab088430a82a3094a1d9c391871b2daa5a4c38185072daf123ca6856d5844202d406781a70e46082c99282fd0c2a59fc3b3968719165a6a582d5f5160947160cf91c4933b26746ca47678ece0e7aa25c08928955b3e22f847123ad5ae623b846f08ba404a79bcf931f2a119479b5667aa62329aa63cca116ae0c0c6484103820652f269fc7230e361c0c13a96b90a712cfe398872f298d1f4e08d84cc8ecf0dcc2df86df049a031439193252cfe5b3c331865b0cbe1bf42f896c1282a0f2c4838329042e06ac95a839b24fe033cb3384cd04ce09ac1fb92fb090e140c3b38ea516ba109c5aa477596762d023b3d1e5062a5b54b6b8b3f2d36076466c8c971a7e2d7a18ad1e50ece5a6c8258f4f28aa1dd43e98315062e0b7c0a98fd28ecf1d9c84d56d7adaa2cfcb4d85a12d9205645ae4b3f8eda41d47a28159167a142459f56d5ad8e1db484c4907acfe4c94b2287230e520884105918505fa06e448382a105b24ac2b69c1ab25695b46391871b0e055b3e391871b0e060e6cb66c3fb2d97162cadc56c99e9e076479c56c7a172076481c55a3ab465b16213894ead87335c2138cc89b6f37142138db6ad830d1c1cd567f8b3259fc10781ab04415ad6b5a82d8ad7f161c85f4c35953630d41648c16ad7b42940ec9034a1af40f40ec90bc9fbb3f647f284671fb93aae06a846921ad243675581a512195aee13b965904dd5ae69fa91caad6f09dcb5ac28504e94ac69588ed91d86075c76452b1a562076c0ea903aa56340b40ec906c981b30345e88b3125622f3ab59c5850b0242f2b58c46921595abe8c28220ad5b16640e756ab8e461c02b54c599041e073a93cc03724f14af60ec92bca28b5aa423f846922895aa6897846b22495a9e23490ae981b2cf46068c1aad4b128c26656a3853e20dab50d08f20620764766569f90aa5a763148654ad373b2c83f81d9205d5a668448fa908d6424ab4bcda7084e365ab4ac10104e95a4e32f84d2ad232f1c1104b77886a))) (q (ReplayFast.packedGroup 6 0x198c32d96d3072a133406580cd04420ffc30a834906da461432880271c2133ce391871b19e6409c3814d3f8e5220dc43395c3053608dc8c24cf3862a0264b6987230e361ca406580cd2cfe3bac137870304ee133477b95390a6a4d648e585612b71334e0eb9038981b0b1458a4317802e007c03c40998132087415183172cda141c606865f1843550c2478c20964348046f384c51641308649a89312d1d3036ade83178c42026604c8615062e0c545b18c210cc6196cb0f8bbc915f2adc2618cb0813330843318317062a0d8c04c966d292e55cc29795d0862f0264b36831500e20c5c4578d5f1842198c1b24bc7956e12c46694baf98fe06f462b4943894e12f455c48d78af222d42588946915f0264b378c21072e0c5c30886152c3e183432d85790cbe026418a80b711ae0a8c02f8d5f044206ac39484cd06da128c0c0927d12a622d44a18f8511b50c5e18b831500e20264151805f0e5230341a396811842190c331865b0eb62ebc5e382cd19e639b4aa190b30c36320c55e810b115d33ceaa190b4978f088430786132b462f1a610c71b01325aaa606c317072d2f0e65d842719852e8e4e789d3087e271a483c5c70781216e64e966116a51db63b683d307ca464a3b6cf83079a3e3a18bc31500e201bc04c88d70e621ca418b81a72b7a197c266876d1e3a085cb0f9625019649f409b92748edb197c391872f0e36216c48f431781321c8c38d876d062d15260139184862f026418a839500e201bcb3682a300be1c8c38d87290a92587caf0822103560b3438080cb0c86133418b852f289e128c0848ba3120e18742138ab52a522d525d1d0bd1cda22be4578907920e2af464195d719d122be21385a1199d0c5eb1287310a7222bc43f810912062f0c98f8c0d1b9e37145d18317162530362138cba97872f0c218841d1b9e375c58e831717592f0e66290bd0e8216846e28ba32b362c4a457c539099a39bc017844b2b01152604c87230e36085c16c88af0e01041e21a842d084236f204cc107062a1c8c38d85490bd6026430a961f1abe0fe4381865b177a2d8e00c802100f12a3621a8bde9347109c4d14099862a041c2a48baf0bd61ca404c96810546017c546821703560b343e895e101960d8c6d48ef717861bf42979557089e39cc6d9968719e62c145b18741084e4d5c6cb4bc38e525a046d48e73160a2e645b48cb0975f14d4add4a8d820e152439480992d020c5416c8e2d165217ac1518baf0a0e2a346b54baf8e525a0416c87230e361c0c32d826728ea01e400c801b2d5d2a3639496811dd653447768a8d1819152608385bf062a1c6cadc85610cc6152410b81ab059a3414a4b80cb278e2ebc7e183c71abd2ebe18a8ef71a7d1526adc86630e52026408396810e461c6c3818507054636a47f6410781320c5403780711d6e085c0d582d3059a587c0658549204e041a483c19b03422a2a083c6110b7e1cc4391872f0e361ca438195bb0cc6196c2f896570af2041c013802b120e04740c89689075e3772483c4a12aae060473d45498b7e0a8c391871b1a0a5784b1285f1072e5b341fb87032b7654c46ee864304d6241c2a487759be248042a5c4271bb2131458c454980be42c43ba907b0a9615245d78bc31aaa1a7c4358789200a369c5914baf884e2ebc2d08e271f2e05645d54baf9bb214745d747759be61dd479b8155184141e644290d308ea116c80c4eb79d6e0264813d6cd072d3ade04c871b0b7e1c8c38186630cb608843098615072e0d1cad1918497132e242878d869b4f14745454d47a5460ffa04cc0992d263ada679ccf31b4e56346a34fed891e215a75bceb70132134c16982209e1301044204ef7807e56ca75bc0990c2a085c391871b0e06141c25282a32dae35aa757c375070e459a6b5c48f1ad52d962c583628fab04a496b832e8fa3015cb5646518e461ca425181810a01026618a82a300be1ca41ca865103560b4c16680cb0132190c331865b0dfa09acadc83ff099a0db425192b7021231fc66c8ab70342575a1b6c7310e5e125ca2784f703210c5e3a0959a81330c5432880cb00e201bc10b961f05a60ca416681ab072a0dcc2df82a30dbe031439887230e361c0c5b281490a6a14cc26685f1090e15842b28d05289e49d4204807f013232f42188cd68133093475783170fa21f54003877706da3adc01d80989d6f3d242338f5286db3d0c04c800106da4212757d07320f2119c8414b658e461c6c381831500e2587c03785bf16ca10541fc85f10ac22ee4ad9827497731c8cb19949923952d96391871b0e060c54038806f2d5a587c1ca83730dbe09342fc87291a0a5784adc95b307960fe42978275099a513cb1991cb090e128c0a0810905fa078459f8df31d5e2d945bc8bb91e5a3eac7da8fb91f5a3e7c2bf84431e112ee601e815306a23d1479c844388861f925bccf4302a63ea25b2cb7916ca58e45dc4eafa10641cc2c3834f0fd65a7c83c4c29879a3d1a485d1d908d2409a328c31500de1ca4328865f05b23c7442dc8af2d59194618a80cd019601c403783952cfe5b4442d82650ca214d493e95b9026e158cb19465190b658a41328373094a0a8c12687310e5e242c16c868f098e114c08e81910ca20504b198945167f30a4b4c465188a6141c2df86df2396189c2b085f10796194424794c7167e30a66148d69ad4e) (q (ReplayFast.packedGroup 6 0x5bc4aef8b14ade30af41648ac8addf10fc52a4f83824e067c9bb43e787d20f9c7c156bf87a60f9484355d78e521f4414f55478b860f1a8b0c19f26b5455e8b0837d22ad4e3eaa381909ed34e3c7b383cd1ed14e3e1f283d32245026e1f2803b06a64e3c04d54f787fe405c203519d87c64672208c38707ca10428e3c5812d7d1046208809e9f330b1ca7b4d8b965a0b146c547af8f5e3e641e991c6a7d74fac6745165a2ca102c8b45541842a08827b8c1b71ee154d619281132a824d06340829ca43708d414c51d3a6ca05928d2c323064a0994121519d87ca0f847cd501fa4224db27ffcfff203e469423491d29fff3ffc23a845f23391dce26284370fba219440d8787059210e43a09341021a50fc3b9939727e615fc025921a90c7218c0b895348bb716e42ed5391973a148c6e4510d803a575a412d39110493f561c38e549fa318a422347cf8f9e3f542338fd08f9f11fc234910c8bdb162c2f64263845a3a0c07a82630f9d4eae291819b27555bb62848e3726ce4b9a9cec5152739204641088108e1719fc24d44e58e1a1c2c21f849109ca20664118818abc7578c09256af864e184c399487b82865aba375c87b0dd55bae3a8874d0cc95ba691b9675244d5b9e1688850adc7051411784532dc55b960a296e38db60bea43dc87b0fc20cd2b70c67f098e1282b29d653072d5b7e1cd84d2adb705e40b256d78aca15dc33256d58b1a0d72b66c61108315b1e0b08100ac9b0d242c4964ca79b1c6c38c93ccaca7594c3ad56af827e00ba99ac49d09360624394841886674cd419956ab88261054394818909455a9e3678504a737104c20a8723273508be0a2822ead47174c200569f85a60cf2b4cc6d30dae15e2b48c609082d5a2e3678702ad1302dc20c568580864832b3fc729094559ce00c802b0201598eb2284a2acaf1d8c92b565380820e7ab27c0410eb51e560788794ac9b170c2bc4805900a1fd2b24c6210e65478e12f91e2ac7b200c3ff56398c1258c63a88624ac531d44b12c67f0d69587e00f8100abe30e5403d4559800e1562aebc01500e5575618b8100a78b0d1c1ac963ca53f0fdc3ad4d918c124a7c9e34a4f949e4f142148d90a8a357fca288416aba3195c32e8bbcab9f0c943408732a96f024ca5b55bb8cfe1adaad9ca0500ca2a4aad1cac700c628c2ad0c06900ce2782ac7cfa904b24142abdd3490489553e322957aaa9718ec31b8732aa731a0c399863b094554c62319088aa57119c85546479b9234743238dc6aa5320143f4551d8c6218bc399546b8d86144c37452cb815e4b2a90dc7dd10364d04214946b24361f8aa68c0f1095604949278490a98b1e3c3ed832ea93719f433d8578a72f0b149cb54998ea60b4c428547d8ea24c0c33d86570d6d50fe33984b70d454f3625081890831488ea589223293d4e5e03193f325af4b5c931535b821a19cc3a183370fba1e1c40d8865119a2954235869ea683043425b954aa63f4b5cb2d53118d9e1b2c3909275898e555a919c74f05a6592a900c74b0dfd47661649262a39717649a7809ea35b069c06751938cae2e6a86bc74d0c4940e633f84a0889b1134282435785760d5a813c0fd02d9405e2e183c89f0b563c7c250058abe0f227f6c40307fe3e3e2c5920c9f0b31c4620864d18913dc60da82149e6f4d041504f1d8b1251f42f743fd86920d1c2b885630bde0ff2786c633089d32466508c69060232422cfc59f0d45242e48591ac926f24dc49c802e9def15742b385ee9dd701dc02984189d6f010c1af4e7f8b8217ba713c7230e2e18926f3c1b11ca92cde1828b369bb352b493e853e9abb2e1c6ae830b1b09301e59c8c230616301a5e2c3051789375e3a2873b1b192e2e28e850917152efe28e8509177d37169cb809e9b4f598c895837522651dfe01c877e9ad714247864cf38d0a568261ac2b72a9d308634590168ec31b3c3b04a4d8d1654e21b6c6d71cfd0c56193935a81330264610964906da5b4c18a8729292e2d8c61a804100f2015c79a8837149930d618a836d013233ccb698c35292e101c200852f1a7e384261ac31506da525c04c8c212c9233ccb698d3f1cde1db44e08c349a7f1854304822099e7308404c836d2da61884110967f19e533feb318385225533ce30a964d0e5233cc41b8d3f2a7217ac594810707ae5a0a526ca4d20d133ceb268c359b5241a2610c36d01325b6a433c6fd04ed0f5e85981d7206d0db6433834706da0264b2696d30e520f5c41b95c32d1e3082592c2c5058e2c92610c729106e570c1a3969087af0264b2683d7181b550c8344bb987d60f447b44867872e0f5e1b683150132593403796d30e520e54b5483d7106e219cae1829b046e59bc69f92df04411db667f876c938330d44e08c0d1af5270616382cb15d915262a483e307d63d9a2a4d12d07ca3dc21ebc31500de0334b5480cb072a0db404c964d00e21ca44e0865b07ae101c2008535099a56cc1a49539177209b21ebc9c10cb60db418a83952cde0264b2696d30e461c6c1eb87050a0e30821ebc2210a920f5c49e893b2309152630a83490a9239ba4e0c36d2b79198e3a0854e8ca348ec1a743d9a3423e541ec91c286db188418a85bf01325934b69872919e6198c32d86fd0be20db4b3f80cb019a088469f9069072e0d1c8c281b9138209b425091fd1ded0db618a80992c9a) (ReplayFast.packedGroup 6 0x10027fac347200e119c7fa500386920d2c804840b20055e9ebbc8934af4b10a421c89a113322692bd1c421086a26f2bd0c74111954c4e989866292bb0c6c18f895caf3f06540ce888aa31f0d2c339918eaf3b01e46fb5799821a2332bc1c5750ac615c42b5834b0ce619d441493f711755e0615f82cb18e15dde2a1819109321ccab04c1a12c1158d61639558ab571d5442852f186920d2cbc149b986164bc24bec34b12fa4fdc4dc549586965e028cbc34b021a042cbc8518f8cea5e42808c34b0ce619d4bbb49cb8c0652524d3d1d91269234eb1a88308c5b0a9caf544c18692109c6af89a0838f18b40e343ef9396404425295ab0982234c1f784c5134d234e1a383971181130626184a52b5613044695011938615d42b185710ad640424e5c4a713962322808c4bd1051402e4e7821d11493c2e2fe89bc9a0f0a8c6834187830e1cca1eec34706960f74785846508f6465a7bfc26b02090f761a3834906963fe480590112036135c23083dc8f5b1a0414d42319136258a0e3c0d705be08c43d681c69d7704e417b4d07867a22fa5c1d79906e60e64011801b00f10f764e294c92ede3aec4e643d99a0e2e0a1eac3d907aa463c1ee8f7eaf371cecb015799805200b4011801b126e0fbe1a3839687ab0f541f78f8aaf2f245c1b3891087330d1c1bd8398902708cc14d82990e42204a8dec1d9206d24e620589a087330e6449c4597868e0d241a5918f08ce46f20e0c59703815e561a3834b21a6469c810d02108d24752bc9c7210e015e464c493f713a15e3e18e831f12b55e36bc58029068e14d4a7b578b8a5e5322b53c3491abd4d9e1a4834b2d4d41e625290789d2b17d43b6499b8a46066c39d84a71d2a4d9c2a7499986925daa44dc89b042e5dc44cc889b0436109c4cd5789899652a42515787851a0742bc2c5f10ed95e0e467822f11795e0644b93f711495dfe0bb833ca9eb1f1434d489ba9ea226a4ebc7410e8a275abbec9bf083a26d2bbdceb1204a1b9cb4d577983524ad2a7ac2192ee20d1c966839b14a13ca6490834706964b3446a80631e5125b64b5896d117202a4a7a577791c64fdc47754c986920d2ca644ebb8a46146c47648e791da3aec4735775898e56ae33f95aa91375dc44cc842911355dce119826eaafb03d4326957caee318541a480c1082d3c3e1a496909e170d1c1a591cf234211a480d4ebb915a0dcc01183470036222c03a80651d763c2c78784691d793c2e23284611d713aee1a3834b1d763c8c23d8f0aaedf04ec9d445118a4a14444ea576b8c12104a384c349014e02a43844def8e9e06a46f749cb898a12c4bb589cb0cfe270abb6c34b02160434bb2576b894a12c4ad589c29bdf37bc428576984664d02bb3c439138d5d964bf93f713851c264db870912c55d8e2589396826b04d407d8168aec318ec227575f898e58a2683c31116cd2e0e5b38b831a0d5d7618283f2aeb70b3cab557598b1217c2babd7571f72095c7d1575784aa098482e57558e6613d4b8b57538df61bd4399575187f2105aa94d52908755d3e11982da976b142c290851917695d3626586bcae9702441e4558fab1e424a5fcc2bb05522fe2ba4c5bf0b821ccaba3c4c502160adc9f949efaab227bab1fc3132c7d5d16319866c9bd312ec6f45743976e2a2c07a8ad0ae8309ac16d57358e961af288fc4e90a7535965488bd116622f845f184c52ab12f16330858e96ff447c5e28b7f062235925e2c30317894e269c48a288ccf157c3334d11885230ea67eccfd2e6a0abc1548d10ae7f422c85484691f615cf608a9728ae7718cc22a56b38e521c6c35e43bd81760ef2848d6b3212215f484757398cae19742bc5737876e14ea8f0c4331475477e8f091dea2af1d4c8ab573595a20a9457b5733864e02e404881909a7b1d3ca514cfd99fa2b7415d8d3c88df40042378ffaae6307cc0f7972f8b9a0beab96c09308015cae1f2803b06a55ca633f849eae4f2ecc1365725816e02c41e251538b0e16048a9572387ca3cfab90c03b291f16042ca923883cb0b7ca4781e4877b0ef420b571f9e9e05547da41e38076021404e876f0ef2485c3f781e30aa60d4ab8ec42916395c6e05b96909a1b086c6888427279e3432ab4c68b2ad150162749674a4c308b49309405274d55b6ab68a1eae33024c2e781f2ae2f552c22a57158b1a19b29cec6331f0b13a422a4711849a3e122cfc43f0e224e72259c6730966167a3cbc10b0f2e30d2926d24d246d55be3a7956ea8a307bc05d94509723157c2b7866c96f70abc9b14b6796ce2e0c5c88b7aae271d247c157118ade1152a8ecde72a394d362a1934cae1f4d24125570d8a4e4a4207bc62901aa03dab85c20d039d5c260d38168ae0f02dcb228826965b355c59654f5863a042c3cd40ada9ea02b2409c18105f512162a78485102620c2b82c685053e0a8411b82da83ab07540ec86a2ab6f1b54adb57038da24a2ab80c5a120fd5bfe3a996fd83560cf2abcc1ef03e20094abc569f8ea65a7a905c1cd0396159c90556fb8ea62142b73c7532dcd5be609d853302d55bde3218702adeb14d4383561183de022cb08515785a21a0435e514589d6113a7eed1451fb93abe7579156aaf3159c2b78249022d3496abc8bf48c8f191caa78d24ade759d49fb56f1872a4de2462c26505b5230e46288c3005d07762d081dc962b))))) (q (q (q (ReplayFast.packedGroup 6 0x103c8c691950c8a118c2358997045e2754292c43f13a20d2c9fb898907de235417081a1232e0adc98a440f8aea158c332851102ba0d241a5881d0a4a470423087d7081e165e298822f1315103e2ba85630cca0d24292834b238211843eb846923623a3c1f791c9068e14dc20085d312aa0d241a584cd27ee5aac2cb89550e6e103c45d8983034251ac95c8882881f255439b815d0cea17ec46392f1081e21f4a3545fb8cea17ea2cbc3ef11aa26243a081a128b914964aa83ef06920d2c322864908f2165c23391af0a4a0dd4b9588d5099a1f9424393f705c2001c4c4883324ae53d240ec02d00360d241a5881d08ce11fc0809008903b15d42b18665005a006c1a4834b238211a4080900e8a4b0d241a584671f1114464a2881d0a2215d42b186650a4a26641e5815d12aa0d1c1a4834b107a08bc29b977d0fae19141e691aa903b14944cc83cb02ba0d241a5881d107a08bc29c9359112a00a42b8821b03e520f620e898c903b0d1c1a48d13103a20f41e68f80907b14944cc841d02ba263440e8945005a158c00d893d0fae4f049e18100903b14644a247d7868e0d241a59191237e119c8e6452b8cea0ac434f45258796158c2b8834706925e12288c3cb0a56149428888f48dd30d2c4c893f712e90e96390870282bb05741d283cb0ac615c41a383491d2905c608090dc82bb05c40ae88dc82e305c44a2976f12aa25642ba8563074a199416e802d005215c4322851b135e207444d824b03ee443c87d82df22f905c64ac8955069605c44d687d727ee5ec437447d787de13345c146e9805a008c014801b06964fdc4bd88c30bf70adcae441718a0e25544ac87370d8a0c6c1f78531103a05c42fd897f11d2228c44d89b712c6180c41e88350a9e068455b41718a0e14c40b882dd005a15d440e824b0ae20e9436e895512b2158c33286e90cea24b2374c9af113614c428386e90fae259430185fd137626644e946e98c8a1cdc362831b068e0d243d088732d461ba23ebc9af11360d241a587d72d565eb478589608faf17e409989af126a141c362899912921f5c18489268faf191439b83f30dda068c43c87d72642103410e88a0935f1b140d2975c9293150c1f780230052226c49a83210eaa087439992cd01860e6413a849923e123a618282b124cd05c640e894912aa256439b86c506360fbc2fd89c5138625fc4518133136e05c43ef883d0c06258c44d830511d120764aa89590e6e1b1418d83ef06964fdc4d785fb138a270c09988a3136e05c441e860312c6226c249c3051ead05c641a881d0fae153c99081710816124a451d6a713325d9c45149af86964fdc4a4c94912aa35ac4a645118a0e5dbc2884959874a2562474c2b11cf10b8644181a111a905762ba8563074a199416e895507de00b401180290ae20d1c2b5834b025e23a44e6851d0e82066c2a7882f106220e43c787e1135e26cc44d81f712d23eec125898903a60b840ae80ed1f7a06f449042e1868e0d2c17282e121ca43a423390e69f7723a41d289b3113625a449a895503360fbc3a089cd0a3a153c41788390fc226bc360834906961b244ea8505030605dc418878f252225cc3d882cd1f760b9419e91f9268e26fa7ddc8e9074a25544e6812f25d223524d9c955074a23a40cd83ef0e82273428e854f10721f841818e79058e24824d7c19b0e82463c18d87a1135e25a444d8303066926be30185fd137e26644ec48e991d225124b6c9b72d4e228a474c30b12aa05242ba8563074a1994016834700360d2c32281011f751c26b5589be8a571c24295852713991c264da852913590e961d2978b2992141c38488e912da5eba4d4d7ab135125b61f7821d126a0c0c7ab48e9874a4d9c0c1834b1cee5e2c4748349083a10544754709874a0d2c73b978b0e1223a4219888a8e130e94bc5936703061c2444f8349085210544d4489588661074450470992aa1d0444a802d06960e9473b801b02021c24a649367030a05dc367978b0a820b744aa83ef0aea0d244d789350e9e0cf415182cd04964b341cc95810e6619c496d883310ca500434f4895805a0d2c1d28e770036040438494c926ce060c096978b12aa0fbc2ba8563069219acbca9581099a105c9fb874103364b6c41888390f1e5c344b68894935f0c0c1d294c90a0e25541f7843324ce0b1c4464709874a53242839367030604b418d895507de228c3848741244a5db4464493d868e0d241a59191237e11a480645fb92aa0d2c9dd43a58bf60e941a38349127a26c44a8c5e9080124f649e8433114d24f69c2841d13750e962fd8951074a24d410e8951127a10cc44843a593ae0fbc971882f104226bc1d28999136526be4eb895507de0d2c4d68d6b135e4fdcbb2897a93af142428589ac936725541f789b71ad65eca4a8d7a90bf725444d985fb084e26ecb538439114d26f621f95668bf725541f78439137a5a9c4eb85fb0bfa26dc4b08d6b0a12226cbd9c97d2ecb0ac424753bb8ce619d4bb249d793ae10e44de84272d4e0c6c4aa83ef136e35ac4be867527765e3447549bd92aa0d241a588a31ad6229421396ab114126cebd789bd136610e444f57b18cea25ea4dec95506920d2c20e89bd0862271c4e98d6b2d56273abd7d6a7137a1074bd557ad8bf6180c4b357ab884e26ca4dec9bd086226a27fac40b1fe95ea62f483470692) (q (ReplayFast.packedGroup 6 0xf740ae8753067a06ac0c9889b11ea237c47883fd111655742638833105e23bc40d87b1087e043424887130cf2216447181bb102508c6151817106960d24117823127ee09ec07982bf005a006c08085750ac619b44908347069619346b4900084f725cc4708971133625ba118c575054605c42b1866d005a006c080889b00460d1c2b5834b048e074c7de8231055209ec47087cf01e23f3a118c575005a0a8c0b885630cda006c080898911c625ac32680f11f7105c60ae89350ea6226c01485710da20cf40bb81f305f905764aa82b102ba0b24170415d86960d240ae822f04620ac40d089550e820fbc0168347003605c408088ed2022138444188330f0e1f1443286a30d3e434c26693f711c61a6cba381d911b105c64a2815d02e24f0c11586d106960d2411782b1034225541f7840f0a26571428889830fbe142441a88828a270fbc2ba802d0ac6006c1a5866b020a091c6a297948a23057409c817127861b44158851112aa57144bd85351bde269a207c1a10e8219d40858e0e82bb08c415881a112aa1d040b8851102ba0fbc1a5898f13162394207978b0a6a264c284888310661e1c4328513024a03b41ee84cd090e386437484a30cea1c6439096f70d3d144e158817112aa0a8c16497a6846325543a082b102e214440ae83ef0462263c4c592db2f1620cc4c9881b081e566c15b96ef0dd1103e158815d02160434374423186960d241178955056208c4164840f12aa0ac416483ef138a143c247423186960d2411789550e820ac41f7889b05c2103c11889c52eda258cb0180a7015e25b2207c9550e820ac41f7834726ae017cb6f839885c3226c158815d12aa0a8c15b82cb0586241497e82e08563103c0b88955068e0d2415888b10b42254446842b1919225543a083ef0562103c0b896a72f1a22b496d883310ca066cbc584e1005a006c0809783068e0d2c34e86a321a60a8c26696d327ee22fa158c15d117a05c415880290ae24d640f99771111210a446342b182e2103cbc582b109c2271428788ec89c3142428e88f0856305c4207978b12aa0ac427083ef0e82220c96d81a3111513864aa83ef138a5e8447642b191920ac4270815d087e4bc2158c513106621944aa874102e20fbc2ba802d0ac600a42b8856b00360d2c158451382ba22f2270c15d117a20cc432817112aa0fbc2ba802d0ac600a42b8856b00360d2c2708741056320a4bc1810127ee22ec289869f056222fc44d874f1a0e05dc0f992a68a2722ec46486430a260b6445d8023068e15ac1a5832911360744458958d116d144e0b886d112aa00a41a3834b1fba0ac445f889b0e9e0cf43808177278e4a9a270c487099a0fbc1a590a8881f144401680230052006c461440d81e2578a1fec02d0036040447342e19212204c480423186320c7c1184171928a144c206846907fa05c4170840f0aea158c332815d005a006c1a4834b0a7608bc40e898d08160404803440d87fa05c4170840f0aea158c332815d06920d2c8d9840b10790ff617089550c8a23d41a5834902ba265c11789d50262144c23f8467005a006c1fe810120050ff647a83490fae26fc4e897711abe10544b488ab014a0c7c0cb88d5232e207a0b8c2e10a2615d42b18665005a0d1c00d834b07fa10342308170881b00b400d834b23ae11ec080901887fb00b400d834b08f2119c23f810120250b8628882e109c21034bb7840f0aea158c332895506920d2c28d91b923ae102c29289991abe5aac5d1843907fa227a292c899087e26ea270c34706920ffc4da440d85c205744aa86450e12265a170c51312aa141c170864508ce11fc46a918f07de0d2c0d09197110620cc3c3881b024a124415b979085c3103c2ba85630cca25541f7834906960b848ea91b30816133424396ab11310b862928537081e15d42b1866512aa0b8444a843f10f90b8628383470692102c74284010ba6253420684e1087e165c8c7874125560b822cbc3ef06961cdca35887910e620d43d086750852109c9719495126a087480593f713091496288815d06920d2c2cb45138a2205741a4834b0c92144c2cb8513081e25541a3834b114219144ea85252306102c4df96a7133222ac21c89d88a4b1914283846b0a4922862ba85630cca0d1c1a5919f0692462c44a843f12aa21f643e8999113121f64aa887d113326fc4be85fb118d21f61a4834b2d4e5aac43e88a4912b0d241a589bb2d4e2664b5588a710fb10e45d145138c92103c2ba85630cca14441a3834906965dbc28987092356462c8cf84d7136226ec4cc83fc8e1304e42ba85630cca25543229601282a22ac2848f288c93103c2ba85630cca25541a383490696192443e8513112a191447a96010a2a46648c3843f08161c244e84895868e0d2c8d5919f09ae23c429496008a2715d42b1866502ba25541a389971326191428991aa90fb15d42b1866502ba25541a38349069608bc9cd8997131a19148c546498aea158c3328955005a0d1c00d834b0c92467c32288f5020223540788ff68c9315d42b1866502ba0d1c1a4834b0c92462c41ec53b045e263440ed6a71332226421c89948faf0d241a584872d5625f44df88eb2bf2231a324c40f0aea158c332815d12aa00b400d8349069619142358997045e275421f89d12d5626fc0808ff4881f15d42b1866502ba25541a383490696) (ReplayFast.packedGroup 6 0x222e16887ac9113043439d82cb0ce654f49f986e52b99221644788f900c621f62bb85650ae615b445a487987ae41a2414d499105121ce0da969a907b55a4266482983720b4cb39826c90272494497830711b509fe4928957061224ba13ec2e904fa09fc94647099246204c10d8709111d207e25d955c8e13248c384881d885224fa40cc74d26dd204e49187092d8a24fa3ebc8db060624ba3e7c0190aca48323c6d6c91d4d1c4e0c482148e13030430a8f708dd32064973469f80c6049a34ec29b05321c642074649aef259ca301c07300c63b2a2cbc60f042915d601686bb0d020b522b8c2cd10a115ae0cd85230cc5158e39087192efe0bea11ec23d05fd144633a810b0f0e1f144328125186a1a7c270c0ed2805124600d875125ed11162589798884b081c11043fd8d4e1ab439943efa4920d4a1a5c439146d0d26394871b0d690d1e21c843114410b860bd818306ca059a118c67d0b390816869888520f2408203bc04100ed05c601b916282bb141427f86cf0a7d01d603a830f061a2eea03acd3306222dba033d32502c9006e00d843911225a9c213894080c3067c98f88cc8053418c20590648047141c247401b82ba019c030802900ea0fbc0b8801b0922008c44d8935043a225c4528893111204440de95e8804712441fe821b00ea0fbc0d292630fba1e1c3e2802313024cac45d402380ea15d42b185710ad6008c41495eb116d008e03a83ef26c5006e0b8815d00ce0184014801b0a2225e444e9385043626844af80af0c0606f410287b10fb2111200dc9350036087444e401b926a226c011856b03a20d1c00d821d112e01dc44981bd1dce3ba41bc8ee482e305c44d2815d09c222a20b8c029130a019c030807507de12444e788d10cf204449f987830f0e1f0c3ee81710505057606292cd02b905c60de8967088a226a0aed6c12f4a006c01180c500ee05c2033c0610052246c4828067111a0574487842505c105760148061123624141fe8067863a01d41f793850436244447f80af00ce124448b88b1021a19e49f981a1122a1e0c3c388170eca20cc4de812d2aba24649b3892080cf008c1a3801b2f3a243a030c05f2d820182032c7cb281501860328023005215ac0e88067134a243c4608979043601844af81bd206600a44bc89a50436257c0de938513420d2411890d90b020572118c3470692102c868415d837a01d40ae868f0b26169c41f92cb000e1ed4a36837080cf017c0b8406580ca22c403388c0805b1d4435a40298462006c0118079005a008c014801b02e224da032c065113a018c487406580d20194446423182ba08c41688935059e0d2c9fb807507de165c46488b92aee123c46a85070a1253244674597868e0e6c0cf807507de017c2cb87dd0f0e049c094810d2eda03cc4b7459780ea498a118c34b27ee01d41f782310b2e23444e7810d138e1d24247959b0a0e1424479976f13a5165e34e815d0b2e0ac497e9771259a0d2c9fb83fd0c921ba4384806900cf019c444470980ea0d1c292c5251de11ba637488c08b2f4b341a593f700ea15d42b185710ad6062478783fd0c921ba44148889118e230403385968dd31ba4034806311391ba603a834706923bc47798ef506ea24e2324d2cd00ea22c4446890f2f2e192234ec23100ea05741a3834904364bf415881811ed201d41f783470692123c28393a907fe275c4d8464980ca3bca270c34909c1165e1b38ef28a4b0dd4779423182ba08c449a45138cf226f203ac07506e61446011834700365e72270cd5f2f45130628e92908927029420b42e19332244203ac2e100ea23041fec347259a0e6a1ccc6fd0be90b8603a82a302ba0b8445888bb055a124a170c2e102ba1a0403a82a307de5a9c45883990572086c45c92fd07ba204c46488d50a2222f21ccc075118e109c46842e1854613020b8c3471bed01d603a84e105c213841f7817107320d2c1fe93f709950ff628983fd1269144e03a821d130a0acc48d4511860a4c3a270c1712d8113060ae8493adfe24d2170c435098105c603a80cd02e20874170893482e305c42b880750692357c151815d07de158c1a384930be217bc1ff874b2f1a141c19e8935058a2432249c34706921db420089a880eb4b3403a4491aeea057203ac3ef00ea0e621eec74b2c9501d603a815d098e05c415183ef06960f742488935058a242448b891525e65bb446c89192ede39dc2838493124112460ae832904631d4c44d8230881f05e419e43dd854605741fe889b126a5bec1ee43fd855e0b1448243dd82e2257403a815d098e0fbcbcf83dd056625d44c0889712fe256c471810d00c6029c09780f11cd10f76bcf895d07de24244468917122a23fc46c810d014e04bc28e80f10eca1e0c3c68123018e056a03ac8fd07ba4bf4011801b00ea0a8c95843ddaee2226c19482c5255a2234212890e82e305c4170c2c511f905c6151815d113624d43a9833d03560b841ee8171111a029c47f43dd82ba1d4c118c33d02f24bf4158417185c20a8c44d893502e205743a98851046223b4bc7897f02160d2c1a4822f12420fbcbcd891885c30a8c44d893502ba1d4c4288231067a05e415992fd12fe0ac6340829e84f71cec2a74231854605c41a58349045e00b400d81010462138429d827b01e23eca13dc3ef005a006c080817106960d2411789350a76))) (q (ReplayFast.packedGroup 6 0x240616996d291ff129447f8427164652ec2539729164d23fe2528b19094e12ec58d9729163d23f633086590af123e66f48c41097a2a8a47acd9f098a2bfa479c0dd04d2041207bc25f023e03da1a2c0d508d20d12478d3f50495235e46b8115093923be92c822e91db1b3ca6b4677896e19da475c53102765c22474d4930d69239e4a18bc691cb14c41db83fe91c7051436d941308a60bea0b3c8c902cd238612491ea91bf420c12c904e91bb06a43a7813b1cee14cc9af48d9817e00ba1f9c1a307e52236362888c91af126c7168683048d23563678700885f161c329967710be10bc91647a58e521c6c35b45af81e60aec255810d2a9a0cba2d6c043284907063d281c08aa316bc2a885ac8dd31ba4289401b80365ce2468c01b2d3121ee00d887a919f006c8e948c980364d92463c01b28f9230e00d949a8c03006c30048c18036574245fc01b2c6522f600d89129177006cb4748b980362ef245bc01b1c3d22d600d8e309167006ca0848b180364f92456c01b230922ae00d93809153006c98148a780364b7a452c01b2425228e00d928082df006c0b748a1803649b244fc01b240d17de00d85f6805f006c0174579803615e244ec4bd2891226eb599630913319cc95581fc912f268c4cf4895a0963b12449c09910311f560cf87d482eb05d420048918a0253da447c03b06a1222e71a8e5303ae38ea43ec67f098e534a0c3c185030d21ce266839e8c07066c30144c18336130241dc03f1efd0f6619483d8905302dcba8481d9c6a5472259c73f0965204e52c8a4e847b04f411e47d7859e5da23d0c63b22891e5e36795928bdb044c90d444d87ee17b209fc13f08991c5633d91928d931d246eb43bd8c1a0ef233cc0dd2349192600d81f90e124bfa301c73b26f515b615594b48a23065452042e986e6579a172c3132b9504ae165812a84ff0b24a8441ff88ee5b3a0fec19513ed07ee0cc93be81471d0c0514175880e14c41e4402783f605d49c2888f004e10cc49d4175804e21cc49d4027804e223c40e81fb271609fa013c27f03f61d340ba85e924d614d40138573270a0f2420141fb912207f44a781ff03f61c240dc81b5036e23e40de90c5218e0ba4116892510521c5439f895283fb253c0ba81fb12565b9c30141fb83f60b9449d827f0aee15942b9856d1ce257bc9c58b7683f707ec0ba827f05ca24ec29a9415264a017c0b680ed23fa1c242bb81b90aca15cc0da856d11f222cc0d081fd2ad224ac0de82b3021604843c187c30d365b84ad241fd803622cc0fd817504fe0b9449d8535282a4c9402f85770aca15cc2b6894711ae07f2172c1fb0862107444a894e83fb04340ba827f034206e40db92cf125e07ec384831f036a14d4a0a91fd02da04b409d80ed1296048c36487830f0e1d94057893f2716253c2fe8745107619c433c81fc84fb0f2c0b6816b23f60f6c98b8706840302dc20b41fd854224aa0fdc7091132223c47c817504fe06a4b7c977903fe08040fe8953129604cc38480a7063e008400c807303f622ca0fec709014e0a8c18f81b9036a254c4a5892b026655a44a381fd116508060ba81ff0042006441496e700e624ac38481b9036a06f449288b3045a018c77041ff837206dc13f92cf125d07ee0ce879705be07ea0fec4b7021a067403193a283f71c240da81b7037a018c76f4175840205d446d819b037206dc13f92cf125e04bc384831f10261f5c16f82e5126220a445989530e8213140fd82a3059a24ac33a85110f2e07fc41d41fb84fe06e4324826c82eb236c0cd81b9036e09fc967892f025e0804384831f036a40bc82781fd03f605d44a7874504fa24ac448888b0c0723e4b80895282eb06e40db827f259e24bc82782e90e1206d481781fb03fa008400c887d125605d4498821d111e23e430188b282eb1c2418f81b9036a1d2497087df0fb205d444b87a090fb21f438442019136080413f821d111e1d3c219842912764dc449f420191f2226c0dc81b704fe4b3c38481f90446253c0d585fd256a0804409889284030a8c3848829059a22cc4a982011255226e0dc81b704fe4b3c38481f91262087c11087d725c21f643d89347112908060de810b0cea0802400c801289522660fc821e90e7107449f42e7ad1253da13fc87304fe1c240fc893112ae23e44978305034a4b843ef87d90f62224410f82e7259622569c2893e85cf06dc82181b9112a0b9c82748978ce2581244ac709063e06e40da81bd03f624acab48947276222ca448c70903f20882439c957037206dc17b813911b609fc4398311126121ce384889110e621f60de88f890e706d4817427f8e1206e401581b5036e0064439889511f2255c0de873904fe3aec17c88db0d821c5443e8925062603bc07f8fbe84ff21cc4ab87390e12225447c81bd037206d449786c50e2a09fc492822d218d1c5638488f9037a17f418f882912a622cc33a87150d35225644a8891912224aa44ac92b0e1221cc2fe831f037206d4ab488f912ae22cc49789470e721b1444589530ce620ec43285a1059650fa445c1b9036a222a449c1b7208521ce439821d129d22460dc81b5036e0be417b87212aa12236097957c910b06a49b048738e1200840da8019110a23e44ab888f10fa068c0398873111a24ac0de8ec2911b006c2bb81b90aca15cc0da856d2ad2251c46b88892b4a) (q (ReplayFast.packedGroup 6 0x13e40c3499789f60f224cad2ed1489264e4c984372c5d264e52b84291b41251e46885028c5316dc1a185830c524914920477b8d9e051a07cc0d502aa00e44a3877b01f126462059222931f21ec1db8094931b0504017498b876e13fa4c4cd19084e34524c2c141027a00ba4c1c091078d260608980ea92ff22cc067497da7ea59d246fc8df1f4d25eeb448eea92f325e421a8a0b2d12309a4bccc2b14261084b448c3a92ef12f407982bb0e920c344bb440f8466103a4bac649042925ce103971880b7016c02c819092e3060c93b91fb0c1a10624b7c0cd032125b61778190874f00fc1d3496b92d625b480c84791fed25b62308463200125aeb2e902292d31b44381496781824a224b2c4c50e82551490e974692c7023c0c849618d0255924afc6c506164eaa4aec1a91d81175665a8cad0baa32e24aac3c50786172c280493d832223241d349398b12524c5c8862f0c6224442f749238cfe131c35e400d801a4df2488c00d12210ff600683fc923f0034abd48ab801a5cca451c00d2e9121be006975490ab0034b8b4845801a5d4a3d5c00d271d1e2e00693828f030034b08476b801a5c3a399c00d2d5d1cbe006901e8e570034a9a4725801a582a38ec00d2a711afe0068dca8d270034aa54691801a573a32ac00d1bf118de00686be8bff0034a574587801a4d222aac00d27b5038e00680e28a8b00344554543801a4dfa18ac00d06291506006934a89bb003494d44d9801a21ba246c00d19c91176006891e885f003445143f1801a497a1d3c00d243d0da6006921086a300343994191801a06420fdc199061a53140fd4345801a06d437886f70bc633942bc433f8afe194c42285aa83634fa4491417f80723e92055c5690c6e4cbc150400d801a1eaa027c5550755003600687251ca254b41d1817f007a39541d385ff0fd221342c08de7009e3a8c9238690809f39542468e47001a1c94728952d2a0a05fc01e83a70bfe1fa4426858106d20cfc02781b10156168434a8e9d247e397a19fc17f007a39541d385ff0fd6215434b91e30c5202aa027c4a5009e5374055c7251ca20034a96817f007a39541d385ff0fce1d7c2c084d9067e25542d3842f0c3618ac49e404f801a0e8c0bf803d1caa0e9c2ff87eb10aa1fbc3c087e51012160419f80ab00be255406a862924523f44b4e8eab068a0654991810d0f1501362ab83aa801b39246fa817f007a39541d385ff0fd621543f287f1000e160426c833f12aa391c6f3848d081639641b7893900160034027804d288219541d4979b06a10e9e0bf83e5079a384c0bf83e507c61c94728952d1c350da619f817f007a0da472a85812e5638741aa436986d2379c72c4369867e1f9c3af817f0a86395426c91a30d1e1a542668e4e867f3f540bf41b182fe119c2c084dd0fde1fac3c0885502fe11fc01e89550e4a39442a092290d265a720bfc0ab0e4a39447228041108205fa0c7ca691b7e10a452f417f8362393c0bf818f08ba06c46f3871d0e56395435a869516e9063e0bf8e450e4a39440c783f51bce1cbc38e85430a8a3a1c7518e910912102c72a86250c36376a0bfce450e4a39440c783f51bce0cfc7438e911d32102ca73817f1c66123472a433f8362379c38e872b1c96539c72a833f0d6a1a5423b8b7483633914a8d80aa831f063c722871d1bce1cac0d886b50e5e189472a854506d2186c751869517010da60c78e450e3a379c39581b10d6a1cbc31285431be1063e72281b11caa1364397871d0c4a379c2a0854506d23a7c7408e931d3a0d04314861b0ed63a2ca8283c11cbe385c2d8818e83635bc4055418f87e221248c4417f8a8615144e48dd2815737fc05587251ca2063c0bf85450f56047c0d894ff1c8e383406794f91c9106c62c38e5481571c94728872f031e1c740bf85451bfe38340d88e4529fe39540558e471c9203b41d38e57019e36ea0d8ce0d1bfe06c471e895512ba1a3c3588e55015639641c6893908fe49e24aed2c30361252e9338c60874f1c941d38e508b0f25547228581071a3aac72594e529e639642c38e389293068433995168363393c4a5871d0e5639540d886b48b0f161c4a4495b885230624acc4a7159d255e16387c092ab379c72c8e4104c21eaa4a9c02503e9254622f894f87021d8a4a6c9e9095e27b24a5c5431641252612c8fc0928f1fc44048dd4928b148c2868b708ec712244a08763284d250e4a182bf05722baa4a1ca990576305207fc03f01fd24b64968b0886a300f407c929906a12506244925688871224221493f98da143463949398c5218ac49c8e4a927b150c2a08e6529be3a5a49cd4f31c7124b625884c31b611c966f3871d0e4a141c381892d127a24e46f5493d8a12150428e893b8a362f0249cc92d0a82148ca6a4937802a009408249358bd258c2498ccdb0a1a3352497c51b0a12339a496c50729d924ae58a8d7b15da0b0c6854927a4f62c3c25e8dc0924b249428d85091b99248e4918ba50a1a2e82492cdc90a1a370a491c50f0a463732490c4d708ca370a48dc91b0a3a59a248dcba10a122e7248cc56f0ac217c248bc4bb25b5245622a86330d961c0a2b1cae315020c14541440f859a158cb06829d0e2e103a489c753081e4d02488c6232c91243e2f085e70af124362a080990cbe1d2c36786ff0e6624262f185eb1185241625884272a4d) (ReplayFast.packedGroup 6 0x402e11982f6a0130ac4266500788a608127bec6a91ef9400e17980e5049540062f285df0c46230c5c186f112213f462668396924345ac48d89211bd23f4236ec14302821b727fbc325113e00bc0c880e505413fd69c294bc8c7317942ef86230c42009c4f988a111520b641a886390c5e09ba4ecc9d908753f9e2c48ce49ba721ec4c14d4d9ed22c8474b4d41804a52f2614d6bf18523d0a67ad4e3099533c613a8ec104952bd661182b31a812bceb2287d695071cec960499b95ea2bcc57d899b150524ee19787df106a123c544874919e238dc96d893a99e31f643d887dd0f8a33d4a058d4d259633c267accf52596374a440c5811102169a7eac10b0fa93df645188fc879f0fa41e783e11ef93f466ba8927091d3f3e1b4810093ef13744fb4fc7837a4b2a5dac51d0a362d1248dcbb512353396a8e866487170e2c6724fc1807a3cb27dfc38524691a0e2fb8e611f8e1a0c4874fbb8d0e16727c6c1d7206130a6b5f8c289f130f841f28f6c9eff04343ea43618b160d827b8c60b0fa13cae45f802f01c622da794c53b29ed3c0619181908e3f009c78045258e3e1cc431243898a4a0e4c1c4912a9e4f1c64a654f17853e5d3c150479fa13640cc84a857d035e16541a1879e9e1f026416d4f0b84f20b52783c6b728461af2780c01b0e013bd614582d893ab07644ea4ee9ad7a3b42773c3d31d3d30f654e8c3d05923062772d5231e693b861f58e949dbf15742b486649d8b0f2427884069d87024443d83c89d773aec84d83931d9d3aee1be837f1db13aae75591bb07263c5a755c37d06fe3caa07bc03501ed3a8e1f19529250d3a7e205843b2c7a512a74ed037212e02248514805898a54622ddc5bb081620122dec2cb058a35c21e6c3cd011316f4044840b28ce16ea57ecafd18493a667168b209d2f123c6854e958816527cb1e843a97732ee4b324e938d020b3cba64e4786460bbc7234e91811e00ba747c1ef023a1e02745c2f118552eee16d8bba9d0f433c78381d922fd0bd6192811b0d16064417a83509d030c947404c4997ea2a941618c489d0b42cc0ed8ed49d03046c4b692369cf3046c345823305412a3e2b18a8e9ceb1d343804e71aa3a161c13a4e698bbe17944508e169ccb29dc14e4e5f821650ec34d4e5980863e3a72bca77054139562e885789ca7023c0fa4e518e7e1a8a6e0d51d0cd50bfe17f86d51b81375e6a8902287e30c8c1a883f11bad393e46186b49c970f347c64e49914617ba0e9d3050d6e1a040e94b8dac3a04a43c3883324ba2e32723c19101c2267a722c8a30db9390608d81909c7b39d4aaf909a9c73100420383b50a7538ce24c83968ccf162433385ee9c6317ac2f18a768ae715cc2b285ee823b007408e4e1f8d264aca70ec3b3082d2c8e5db9743164525863a989609c37016c0e543db92aa0f6a4c6cddd089d08f611e898c9c2f29dc1a84e1386925acc47e82d49c1f1a0416783dc9c1b1d2c3484a078a4654524eeca0713b937fe30581f90e120c9c3a888c306a1281e1578a06980b0abc6024df9894a58626fac48d03a137c61a8848d14ee07426f7c28d06a1235e92c88d69b0f361c2858d749bd711ec4b54de992d611fc86e4a3f9496279c1578a3e9bcf17046ebc6d50af137569a686870af137367d8959d216d0e2e1c590850702423a1c5c38b06ee426a53ac4d32b76132a4fec9fd1496556453a4dcb885235ca6e4c60b03f21c2419385e513e5278e0d089e29b87006c3d24dc18db215e2530c42714c136fe34c91de9b7713a4a814db181c64aca6cfc53f223e10026bdcd7b08f611f48974d7ba25211fc8a74d6988f23f7a6abc47f08fa46826a8c47508ee11c48d54a778d121a142bc494d94ee2532533d27314cd353e3a581f90e121aa4399801a9a0f172c1a84a678866299a673c6a90d5e0d42672d0b321160de484b4cd58b8a15e208ec025023930ee94a83508cdf161c3374c2b8d561acc1a84c27804e22845404bc78132571a5e0c8a30bde02645844bbd8116030a5ddca4d09a12e8e2fa86cb0af12e865d18ba11e092e8e5d0837f22cd2e861be83931e012e763a888fd1707230c35b4b7781f622ca5bac7030e4216744504b2d914621142fa4b278bba1db258dca8116331c841ee4b158d1a228a587c59b2f0d2c264f985ee95c706ec71a85870526228c2bc4acf85923602490d15922be3f9c490915a9503197c534c74b0e01297e0e888c9113e064252cc421149105a60c1817b02d1295e39087170d6d293e31b925b0a6d0d2e1a58d30948b5ad416d4a4187064f52402c805087527de08e8190873316241cc49f3918610ba4f6c6f72a3927a6a8e857893b341dc205907493af160491c49d580921654a3749d384be420a1f7c3ef0b752746a6986bb0b12230a4e7cf4f0d2e3d4a4e6c8c9032127260298414938f1634ba249c5938a271c4f080f513b5271e07880f313e527164f38a3701de27f24e1d20328a926fe0c1818901d526f6468899885d30ba4ac449bb8bee128a4dbc87b0a0126d604a802e934f10d44d349b391a213f24d8c0e1023926b66ab8f27165926a66c182af1aa1269e2108d4e85d30ba42148cae93471c9c281455793464a8a223c5570b62111c26a83c8934b17dc24e49a3a826540a4d0cc630842319a4cfc587048d26264c48421131210d469444fb89f626662e583c889f3)))) (q (q (ReplayFast.packedGroup 6 0x548c1ca8e2d1642445a3d9c38707ca00ec2c0972b0fde1de404e9455010e43acb8c911283a7074c246c19314dd074e24687510326009c10e821b111616ec0dd80570fa24cbca0381d3270a1894348867d0c86174c80086c11e0e3abc64d8c51195e32e4965873d0f6512360c9848d14df417c31cd07f03b63b2a246c1930ea2009c10d80c5019a032c0378071111616ec0dd87d1265e501c0e9881d0c4a159c33e848d0e564004783802f12721b740c8829104da145c0a4907320fe16047a08411807610422ddd05f205e075c83f4193832616ec151863886631d0c19849459d320b620c9c5bb03260e7cb4d8e3f120f087477a82d905b60a341cd9325099a4fdc483894506b20d6c4498a6f0caa5204a1c96b694df009c10d96ad039e18942b496eb2d6e520494e85311169251610d8945002619543ad94810b1a5ada4a2d6ad039e18942ae85692dd61d6c02196b6920f1884311858b201a241c1ad889329023394b5b49078c46542c8d996b6916f0fdcb9245bb920e16ec0c984d28b77241c1ca807100de0dcc0c9821d05b20c9406580cd004e086c30c80c50b764cbc77a8569032221ec26688b727ed16ee839902f20fe3d0483a858107ca5cac01d85bb0fde41dc3bc971928aa410a483c193043a0b647168b2120f522de071845487c32ac42588cb283270a8c1f081930c735a6c10e821b03764e145d08caf1562326c8cb8c508327241c35883e121ce1d441518027043a086c263819305aa0c9431c8e2724ca1894380969b05160a14b56839b0026007c082894506b222dc22888eb11be265e6308c732ab22d224a2c01d002639bc3ad8561003e4c946ec86552b0a246c83e4639843a0f84483819305aa0c9426383730d56439c3a882a30436186406286211222228c9c2839b0b164c94806863910320fdc1fd90c527f2238c99d89448c7317d4367891b15d5064e013821d04360b3cb4d8e0103964e141cd855d0ad2004c3ad88930922072c009839b037638d442088b520fa0fdc992819287c3439c3a882a3019a032c31c83250d02241c1f0899724ca1894ab98a6f18ff010403c8c7f09b929be10e8eaf080e141c874499787c2241c31c82cf21ce0a8c10e821b0c42265c9978a6f270a46ea4cbc621064a265c3408911292e017c013821d0462243c31e82a10212227c0208eaf15621f5464d4997a92e3fd4b8d957287c3241c3588639059e0c9406580cd00be439c3a882a3004e08740378071098e0e549c289971c4e1894a3c87011e560f84012908b26da100420388cf2e6d265e10e8907098e18e41679385072a01c40378681064a032c06690e70ea20a8c013821b0c4224444518fed0bce206484a932f0516265c0c884f307fd42563408ff70462009480988d126da49f49fc90c49fdb017c151908b07c341cc20e83e11eae327a483d0e720f518e606580cd00be439c151821d05aa41ec35586b10c72461c4838eaf00820d7c292804100f213743a886250d5631fe02084cb241a538c2b0944f16cb13dc2768fec920f2d947574639843a009c10d907b0196033402f875100de01c42638395270a18e42928e270c4a1c0448384070a0e431484a80ed119d241e845876d1cde241c08e887e8c73017c013862122fe38fc31c91ab0322232443d8c7f194224bc86250e7804e087425291af073e439c167969b043a086c0dd93851742468a873c39f05aa46c487d8ba121cd46be25291b9235d46ee75782310376468a8dcce2d11cd46ce48888a30b121bc42fa51af894a1d44013821d04360b54a0391b10c4a38fc8d785e70bc2393c1188f7ca35f1d4410e8027094a46c48d78624a36318143038e12a35f087416a84a50ea2009c31090fb1c7e518c7be962911cd46ae0c089b10f5609d28c9c21b23262f228d2c4a529a619fc9cc51a3993631446318ab1195e0ae48cbc19f259649c419751959b4e32b28c9c1bb25964e145eb46518b0a19442eb518f859245828c6d18d19520b1455f518d858e0b2c557518b98b64b2c667516197a22f845488bdb22c22f628c3cc9b18f23f545585185807e57528c1cbd115220abc5e648c7918e19f41ee517fa80e16728bec6050c0e23f43d25165ac362d428acc1bb039a451671a848c95d70874575494b98da2d24287894aa23f533432e8490a1f71d3487d9680a21f1d3401690fb8e2a189433e88a899bf337c66c482d99722ac464d8b51105a32c2874c48f1935439e65c8ab119364f4465850e59566331c64e93d1197931fe24794ef125e3f5463f50d98c4a499470850d389de14da868cca9155e32acab88ca0a18f0fdca4650c5a4ce42545578ca101e22d3a84ad26719462abca8a8caa92932c846518ca912922aba845cab3197e043483ccab30faa3272575caeb091e412e20e8c9e95d73d5c64e45bd8b7a2bac1638b06a06f15fc4ea50239a263e02810ca772aa53b9e78b82d89713009c0b5816d007e23224d1c185134525168218f4120ea3b9c83b493ba2ca45cc4a28d2a8327072c02d8193094a07342b4801f03760a8c16c84c7256613fc49d8b8b171103e623280f8967b4ff459e501f85e24cea4cbc569004e5c644cb86dd076e064494b829105ed265e44f8997032113ce2b486dd09e600bc09e9296a033060404a889ea027060436e863d0541404604889f6a01f23243d5500d804e069c45a950d02c9) (q (ReplayFast.packedGroup 6 0x68410d821d189e0c7c0b981fd140e20e40a5879b015e33b69c28c9e995f08742068aaf029e0b6c6578ca319da39166558893270a412c64e4ced843a32a433981a1054632ce7148ca0815759d40558454920f2b041828aac881b053c483821d05b210345d7c4d31c59246e0d3805f0196064409d848f0a0e53bc0b680ed1f05241e0a7840d195e087416c868b064a0b6c1518173120e1d3404c88930c6e0d447aa8baf0d9e131448d848e920f08740a7840d195e587416c811b0d160c94151817315620cdc3ef883519660e7c4838f1719c3531c7aa8ccb922e207c5b04cb3843a0b64659811b064a0a8c01380cd019601bc038819110f64fe42474cb3894a38b2657c21d05b2046c19282db004e069c63f89cd834e032c0378071139932665ac831119c131feb229325019e059432a80b101f603f40174ab18e861cf4676440d829e2c8410e82db054605cc2069263091e31fc3ee850709a21e1c9c28f13156232cc6bc844502ae2d4263fc2a3029e087416d840d10e52ebeb218a7e973f3b548de90b2881b2c840b9802700be4e14247840d0a0e22d42468ab50b5e10744498ab2891b498c3ee8787091e1d247c1848d27e5268602b82308b5f2b041888a7e82fb06140c381391c89053e0be821d029e0cc664d93850b5d09fe3d892ca831710b464e414f829e19fc13f817d0ea20a8c0b9821d0436498c24787d90a0e1ec40c5938506621ac46bc93dd134218845cf882d08423aac3738cd09343141c3128baf1bee01a42108f8f29862d52198cf130661062e15192630fb21ec413f848f0a0e053c33f817d0ea205cc013821d043603340659497270a062cab989a10a4a189463f8406934355cc28380270c4217a42f3942129ee3c5464c89a1059e501c13c8fbb0a3a146c4878e1516c12ebe645925b22c92ac65d78ab098a332e41888b50829f05f4265814e975f108455a414f84fe05f41518173043a086c5d793851e2632bc8748c9b18a22ac4659850724c6069408687dd0fbe1e1c74d8445025a053c076970916a131e6187830d16c12ebe10e805f270a103464d85af8842327a206d2630fba1e1c2068421156a4fc4665440d95624fc4659427f82fa09fc25281c12c8a40e2198ce2d195e31447e38c7884ff087425281c1004e086c0c5d629207238b40c5827e83830f8425684c3157105f6198817d098e0e7a0bec33103820a8c10e821b175e1ac42d78aaf189e328c65081a1021a0e6c9c28c9f02fa389c73a8cab2a265574630882f059e1ec47e38c7682fb086c10e8c4f270a327c057831f03423284151862115d605f45a78c2b2b36103439d8ca50d9e32aa375c41d193916be15192630fbe20d40e0848f0a0e06943a48baf0d6205cc013821d0b5e1c1c37545af8546498c3ef8835091e141c0d287490ea205cc10e8e4d0b5e0baa726c2a31c7f123c2838e01804e22d25d7c331073d2bae992900c8f6704340d0959b01e21c3492846eb916a0baa198c1c1004e087410d8331098e5d7c7268e2d04ff501c8d88fbb04fd0cc603780cd00be07043a882a302e6087410d83310d624e143758aaf189e328c64f8ca103420c7c08680af27e61e0c3c387b10eca20cc9a3812d05c655740f08c89254e32aa375c74924c6069424787df0a0e20d45c482eb0e0e16be38186cf0bd2246a198c0cb019a017c0e082a302e6087410d8e4d270a0cc45578c4f1946327c0d0831f021a02bc9f987830f621d949659347025a0b8c0de81e10322322463b828705ed0cc603780cd0ea205cc10e874924c6069424783310fbe141c3918621106a2e2438282ea866301bc0668173004e08743a49263034a123c3ef8507106a2e24198448d821a055c5ac43318ea2189472682eb21f620642ef85e5221e05bc8d942eb8a0e4fe447194c725b655745b0427f8ea20b548d88f7d0c49070610e81c1155e12f465041c1894a0a8c10d92630fb21ec447381c1097a4e14716827998ae33245d792ca8383086c55393851c5a064e55a8fc7155505ce0c98a91043a064c5e881c117c205cc164905e83831d440c982eb043a064c5e88a91033e05cc8d2802710fa5a345ed8bd90b5e14649e88bcb17aa2f8c8be881882e705cc0c981c117422f4a0e0c21d0546064c548827f05b209e45e8819f065e1f643d8817304362f241b9938517ae4b2c83a81c1090e21ca13fc751032609fc175cbd302e63bfc0c98421085a2f5c5ea971b07ee499213fc193043a2f441518a91033e0cbc3ee878704fe5a3483d86b1098e2f6c5ec844508fa420a13fc19303a62a420b9c193152205cc13f8be082e705cc02f821d03262f4416484c50e860cc433b8fd50fb22f6c5e687b12326293213fc21d03262f44548819f02e6009c10d80c50ea2469413f82bb055e2f2c5e6917d1c1e1a04348862517c61adc36085d30e7a190c375427f80be3d9488d8fd50f662f3488886811e0d05ce02f819302e612345e9938508422f5a0b9c193043a2f441518a91033e0cbc3ec87b123261f345f082d905b613143a1827f064a19dc084817317b61a2cab48f170456099c5e782eb0d821b144888e7517c512360c9821d17a20a8c548819f065e1f743c3805f15d6131c716848c95d72a445ed939927e1123654882a317a22f347ea81d3897a2f620c9c48d032608740e9918d1eca086c062911b0f66444402085bb280e) (ReplayFast.packedGroup 6 0x1d3438243778c162b9a19bd05306ee563a198c1b50e4229dc22e432d9186393c3788350865702441e1430580b6073a17ac63304e90bae6628c9d198e58d45a942e3a4ce434210ec1012d6d086e2d78aae82fb04ec0be41d3894a38b40e04193858a0ab45554173897222ba034c1d3043a01a45e8817315220bac5f1874d03262cc4181830d179e2f2c77686d12aaa02640bb81831c1a0bd45f08b21231d064e03482eb17c608745e8821b179205cc9c28bd705c62f2c18082bb179e498c9ac81930fb10b8e10e806917a20bac5f18749033e009c171833723b20a8c3cd8be085c701a41758be301321d3410e8bd1033e074c19287df0fb220d43d882e3021a2f6c34583510d9e2f7471b8bd885d7074c10e806917a2086c5e48173061e0c441828bcb16622f3c0d381392b8a08cc38b87230db61b6417b8bdd25f60784b8c82f51d824a942aa971b17b62f64076850702122f5c21f84ab268e1ed43c38815119a120c151864304dd074e0348bcd1522042c10e8bd1055e067c3a492630fbe1f643d881d305c62cc4acd8bd885c7086c0348bc902e64e145eb93471d36078417195ec83a701a45e68a91043a2f4415782eb03a62f4a175c069043a2f445f192630fbe20d40cf84c32aba2f620e9c069043a2f440b98be306222cc45e68a91055e074c71f41df8e82192cae0891683270784b35418b85720b1c638414f860652120a5c311169102be0d2832c80eb1b3c1a84069843a01a403a833080d302bc03a80691b5208748c6814a815f0874057961d00ea01a46d4918d02e6086c55881df066e123c3ee87d910ca1ec49c28baf031502be03a80691b5208748c680af02974e14247850726e655ca057c07500d236a410e918d1562123c283814a80d301d40a78173004e08743a88193015e58742d782c50e92077c33f93850d7a1294247882d00d210847c1815716a9077e2d782c524c61f7c41a8c9903be12340348cb924ba2d420efc4b507c1064e3a881930d6e195c32e88a71116400431241938e5a400479340af8ea201d40b980af058a0ae4156890715522aacbad8e92815f02bc24785070e92052e6bc941523fa061448d40af80ea053c25294d30cfe070203ac14f043a086c057918d00ea32a45578c4f098a06840c98b4f029632ac195866303be20bc9c282eb0f624b2c64f432b8a0e148422041df843a086c62781df19d9052e262821b043a313c0b9963f0ad60c2c0a58c611066322465187c52ad60bac34d8c768327087403a8aaf034202bc6548741098a086c627814f032632ac9c28c9f081a0bac96587b9106a0cac2a74441a6e63272206c21d00ea053c057819319564e1464f821b189e077c195c50726e61baa0efcaaf194604340d08ca9098a46343318949106620bc3c387b1025207649654193843a2abc0d08ca90e82131410d8c4f004e064c9c28c9f05d64b2c3dc883503be153a175c1bb037a293463b4193843a2abc0d08ca9231a328c3398cb280eb0874057918d029e05cc0c981a524c6123c19587dd0a0e1e1c03a938505d64dcc2068445061a14842208c64888b10340ab8521024a042c63d4441864a1d340b980270132224c3128e690d12583c20685212cc110365aa841d16a50bae0b98a7f03fa0c344498aa884f332040924075843a463493187d90f621f7c41a87dd10ca1e1c2478507034a1d240b9821b0b5e0bac64c938503164fe413c924d00ea3c54ac5418b8316103462e8cd11f8e321a206c3110dca14ac5a542eb8e9211140ab8b5f16c21b949f7427982e6087410d82eb270a09e4ab58ce084f3062c6658278865708748c68e3e83fb2acc20e8ab4832708748c6821b094a2c84716938524c61f643d8818b098a064c553418b98b632140de918a815f053c013821d043621f40c58aaf1266313c65181a1096204340fe80af169e0cac655879b1942318403e8af12b361ecc44e8fe11c461c342c98783200253449c287b11fc6110464f9347083a15f4921432b8e76566c65041fd90fa328c25881a10ea20acc15f8c7718c20c94340917d1c1e0d4435b8625194232ac36086430ba6146caae873b11a502be43e821d1946043425881a10436313c18f8173004e07f49c2879b1942327c63080af113a03cc9cf87830f624d1c0f082e326b232220fec21d195621f410e8ca3021a12c40d08751004e3284aae9513106631843c3917d0252189402f8aeb0735062e0a78173004e08740c5832b03fa10343cd807d0ea2123c28393dd275a388c80093688f37231c58d440dac3a21f4196c74924c6123c3ef883505d50cae3a882c505720ab4195832d15522aac8be86811c1e18943488ab70d6e2b042e986c10a36557432188d283fb062c71f41df8a0e22d20c5c14f10fa239a0a7c21d029e1034654879b1936169455780691b520b6419282db05461d040d0888719461a2c08d81df169e07f465588930315077e10e8ca919360a8c01387a703be32ac4499385282d1e9e0d38191019631fa0efc0690342169409d8ca50a1a09ec41987a703bd1e6e10e840d155e053c65482d905b60a8c6578b4f0f36328c345811b1c8a07f610d821d189e2abc654817303fa0c2c4178c890f623c5c0dd92cb19d91e6e0d0874104360874627831f064a009c0868673029632ac3a680990c4a39a434493850c6e0d4464f8c890d8204bc4e5414b821a))) (q (ReplayFast.packedGroup 6 0x51341598c84a3ab10746664ba5805e03860708ba4a3a7125c1cb51cd9d2617ca8e5c06920ae17ca8e1cfbb11414516487896b8c0e1672449c1b5051624f2232c89312d611f42324f858d021ad254bca95054a2a5a19bc3371b9939ae16591449a6b2fa41618a98996f2f4c65b85a119692fe615f8bf89473162445186f10bdd27864f084b114712b4656884b11a69368e0e2823095db2bb48e147b59cd615bc7c244f989f21ed2580cb011b4612c47bf51c998c22aa41628bcaa3872b241628d0aa383588431a8f0181ca03847808244a37f341c1e34adf854e2b7a601d7810552300a15cc2bf05722aba56ac2bf05720a9c56a47f997c21fe454851bd8e961ada8ddcd0f159a0b145f74b959602345c0778b9495db0afc15c8aec80eb1d3c03a51a5889a46945cd51b98cda46d6af0951c9a0f171c68351b1ae220f22619d683086a30ca708cc3f0872284258ec9991c221a42197cd6f13120f24475961d17320c3419787dd0f0e46c4582cb052bea108458e51b181de049a8d7c7d12d11469e45c9688a34b163494f51a3891e343a2e5c5c70b9630aa6dec4e908a130be2dc89c294bb49cc52e84291b79284e2198431142510ae6178c33085628324cec1071339468668d84271a45467ea878439084e28d2694d473152131e609381a12b992fce5f6842717e5301620e8d28928730144a18c791a113dfe6d58d6d1b46345c580830f1efd34c669384271a61465e70682d4a3271a446fa518f8e2a22b4196518d804e10ba8c5cfed195927ae20d8d1093cb27ac21389e4a30f51d416a51838b9a1724673517f8d220b528b2c2bf156d451615a8ac2a21f0c9434088a2a1f7348c21c8a32a1f317cc3a58e930d692cbe5979718a1d31d2c5c14c5198a2326a873c74b0e05385e1928e16936b23244da4ae1858a0ab457050dfa79e2c9a86ec3cb0a7e0f3a862c3c5078615bc4784f959f2a054c80d5095a9024fda82bc099108919deb338676a09717cc1928b0f1d265ada552caa515d5412627784008327064c8c15023994e403655e9003858a2f7a7fcc4cd246e50149fb4f998dce05648e54d8badba3e646c54b2fa79e17720c9c19318ee0acc557491b8b9a246c0fa4af7aaae27da545ca8b165e2bda7e0c03b1f8122be09c88ae95034c045404ff5886a335a7f6c43519853f8e39087170d693f56aed8cda868f0d1c66149659c9a3314559896518f53f1e39487230c8222e27c4cd9f080d3df62478ca69ed710e450d4677994e33a455e867719b936ee2008dbb080d2a7654e8bff055e30625fec4271ab92b6656c8bfc9343009c03989a10af107fe0ff96b91fe53cae25e8a8e865b1d2c1964f15920a2ada525c48f14953c4e1ee8ef69deb1abc7be4ed58ac217ba5d6cbd917c62a445f08bcd2bf22cc24ffcbad085227fa688d4fd1a2210e4a7e4ec591721062755cc330872283274ec23305f61c8478b4e938b121bdc45185f09b1b4a5c6b14b8d8faa2e346c646778e8619da732c017258d39366618bd50b423312462d2d51189392e68f810d159139167d880391e9538fe63584b11551388e5128e0788523322702c1892e0a243a462d10d007e01cc30088c528e90d162f583449bd715f492340f788d603da33bc2c90ced233e2949590911b0c24446489d83422272131c64d04c512a601388ce879b067c254437586ea0f32198c7190661355e23b8d569b93177c6e44bc780d22f1a295c7430a551b5605880ce84771b5411d48b78b8622da4c5c19b24b9050e0a1898a9bd31d3c4b449178e82245a489c2d11225243e013890e9baf18f4801413f8da604fa6eac4e907ea157c1e380251b97158422a4d858bca177c6bfc0270af1358e0dd9144911312bc4444d5180d2087a412c0371049098e1858262895312a49ad44118b0210422d4c1d90b5122c6ae188b09177009c45d4a479b96291a65dca21085232ea69cc8a70b39344e87c91b521be02248e14ced9ed60f4c89c4ce1846e09b2665cdcd132d32e60618190964f0f2c5934767a31a1d9a239c46d08e511be65c8d5108dd32e68d091a708fa3fe2659ce9d209122d601388b488e711cc6eb4caf9d8a100256ccd3915b13276a3a8ff6993304bc9dc4c7f84ae415a63cc2c5158d1ec673281b505310f3e1e787b088cb11946f5919e98bb159c00e81ce98b7310460d82c9153d304e16382c5163d301eb919060980b250c5f44baf8c7e54fc91e4601ab86180257acf8915ea0fa47b34ba581ca064211dc23b05f12e1ea58934f24812b6657682ad15b12cde53e8b3305762ce257fc02711652a9e3a886b69153358c4544a07954e281a57acf8922512bae57a8afa954b30145524aa7980e0c441818c12940f2d1459b8b38939708e417b433383321cf419949499c0a41ea499c70711aa14e248dc2f104e9241e34989b2918f17dc24f48b5914e39523d9c7b324cd22be04781f69153356c5c2830b1af9224e86e8de925de25aa3d9d3e10f65222e2fb805c8f6b038c42a47b3a722146c28e8ba48f63408c6898e4a8f4f36146bf8aef170e1cec9ab4749894a381c57f8d9716d22e4a375cb4f12be322236cc67f2e691af61878be28c0755d455f95df195116be2f2874d115222849a6456b914e0d42290cdd506a112e62468996829731cc0a58c60891b31e4ad88caa888b0c2c3014441955e2b04aac8a7e881b) (q (ReplayFast.packedGroup 6 0x3804034822104ca087416c828f02360a2c6de82150e461904456951f1c0201c403780cd095203b40348221279e0a8c02f81fd04790876013806f00e204f446480cd0952032c1b4802f012a38040348221279e0b3c808899b0eae1c2c27483c103fb0fd41cb413d80d207fc110802703fa0b6c16a8681027a1d2c38087231736404c1ca9478827b07f416d82d5019603341d3806903fe0884013807100de0a8c10e84a5072a131c09e802f05d6193c45582871275193e29f8027203202543b6887f028222a4392892085d7101c4c7853a843b07f406580cd074e0b5403481ff0442009c038806f0546017c716813d005e0bac10e88e70f5e12e4845421d854622ac14388df043904f61d380e101c6044c46f89811606343409e95dd1c7e252a175c2d505b6009c017898f0a76100c45583491279087671f8cca83fb01a41108071019a032c68181fd05b20bac04c821d04290bae0fe82d900e2009c06580cd1a0601a40ff822105d60e542c781012d6e09d410a823711590bae038806f004e00bc0348221019a032c32782d91c5a08849e782a300be0bac455828704ea03b411e42eb854625146b287af05d5193e16c802702025adc13a8215050e08dc45688ab06b210020fec0cb019a340c0ff8071059e07f4540969483fb032c0668d0300d207fc11093cf00e201bc0fe8395098e266c3b68101080236dc13a8dd908a611920fec2cf01960334681806903fe08849e7807100de193c080827503fa19fc91188f12aad07f616780271a0600bc151805f13ee40440a081fd11ce32043d788a920f11d5e2b392bf0b2d193e0138d03005e040413a898f2cea14ec3859011080507fe0ff807100de03340658069004e12a470089cd11920da4a86802f151210942e282210416079c32782d905b60a3c8e5905711ca54943ab8c3a8c9f0da4013864f098e4db416787aa951301c40378027019a032c0ff84a906d200bc700950d1192273404a83f9072e4db44cd82d9051e472a4cdc4c7202124f6145821483ff01c403780cd019601a4151802703fe10942e28221279e082c364864f04620e5426386ab18562c242b08db1127a17742f988450da21b3c26f8025011e145c4fb892108ca0b3c648493d8196033436486ab094a009c15192290bd60b5403e8e911277237c4cb46c9804e0b6416d8e911a065a52327c3970462162c58441ff804e01c403780cd019607fc16c82db1a0600bc327811b27ee425443f967504e9193e03880cb019a07fc16d8d0305b201a408096b70c9e1b243f6c0690be51e9e1cb87758b16594a327c071019603340ff82db1a060b6408096b70eea1334327477580d21b2604c95408c9f0f2c065807100de009c06681ff05b6340c01782d9020209d414381910122105443f845304665adc03483730546412436487a6866741d48219073205e0dd483b423f891e2ff211ec7751b021d043a38dce83ff009c2e9807100de0334065806906e608fc1ca858b1fc60d2420c864f10821d6c1e583f70fda0b541d386911c1a406439a819110f61c9411e82d50546017c3d3828511be0ccc49e81ff127524f61ec8b6726ae266a3d3c7a7117f41ec2a3907c8fdb08fc2c5807100d2032c01383950c9e0d2403780cd059e340c017810113ee09d40a0876b04961d2c6f147a7ac3a01a402f8b7f0fda344c2138a890f4e596c7c187df02ae20d45d8955d174d1fb678a96b91e56147485d464f8cfe40e473091a52ca108fe013807100de03340658069145e08fc2f989190e960e5c26386ab159236c445187030be21c8c2ae8215257e0a2c14282cf127a237c2328c68847f28bc9e7868f004e01c403780cd019601a41b982a300be0f2c1cb84a5098e1acc355922905aa01f445f86df0bd6404c39196a9115a08fc38186270a0e14bcb2f864f15f257745b98aaf15e21d1463c464f9922420c83991c70fda193a809cda3085d22fe16a80271c9241242b083ff1b62119469888df050e0a1480988ab117d48a601382cf1a064044afd802f07fe21fc82b853aa4471c2c71694810c7e09d416a4ac9804e01a415185070a7e415c29c82d500fa4fd443d8191050e237c56492231e820f94839522388622dca808c027059e340c808802ea093009c1fc853b10f602540c8802f113e340c16a4e97843e4bac1144d75892208a241dc07109520da441d4d1f8a7641246ec4a2f80d208824f0ca2f13c2123a687c105095129b603880cb0f15292e46f91a093cf29b44f384b11495340e1b480e104e9217e110918f1c910cce6878d031a662dbc1ec86c50a460cca3f6c85f0fda0d3c83948a581c2229246fd75711bd2b265648d1f09623a5a618ca331a162b2468f976317d52c3652d8d4b18622c346ba892702164e5a7fdc17d02c93cce7fd8f8102ae3cca5c7c7c1171d3fee0ac81531ff51dd63ba8d811f0602b290fc6f70de2385a809c28701c20a240c8802f1146404c1a8521b850a5adc2c4921b2c760d1290dc7571c91484ea5b841aa4230cac3b68bc29d230a1c0708e910321436686c8400a40f10a464f520383025b6a6c2c6230b1239c48d98ce50d1236128fcc421199947c620a96890c1a2ea24f2c9e508725c72650c6811fed2a7684f8427153902be0578ca0a3c71984b2951dfa7ae092a5f2cc711cd631c45f282b71525475eb7984cc94f729ec2148dde990b) (ReplayFast.packedGroup 6 0x54945e3921e825308a40658023019a01bc057883b004e0b6c13382d900e20a8c02f821d04424f3c11f8e2d128a0f6410a8f370e46026444f901905f219dc83d843110b604a41db93f887b308a401180af043a032c066806f00e20b6416d8027107608849e7823f128a38b413382a32d5207141458191072e21ec2c6875b0b1a5874013864300be45841ec974b07ea4864858867720f63d54a6385a110da2e2a1ecc4030a76196c3798e54847f099c1ca883d051a0a2c0c8887b24221004203974b0122341c37c8f28843b008c057974105b60b64114806f019616241108bc7042a0a3490d904a815f02bc1104129847e2dfa057c0230d620e5c2c686af0d5207e438480af2306082c212859d13d102be01186b1072e163411481f90e1201bc06680cb054602bc2cb82150e46184c4568e131a9e23f4610883b11ce12e483d40af80461ac435486af072e163411481f90e1201bc0dd96a9103a02bc16a90130cd902be01186af0452033403796a9037620748c986b10d520e5c2c681f90e120bac9e780710196190c151805f0cbe099c16791e310761d5c95f80af004a263c36e8af6815f587473088e70882320409487870fba20cc1ec840307925b940579175043a186c8bb40afacce02bcb2d955d19550f6628384f31efa0bdcb2d86eb19550bae451885e82431ac435483970082163403981210cb218d48c3412180e6015c7328649004e22b467382150b9a2682011c12100460b6c17583d90ea23a5a175c02305b60b540fe86810242443401383d90aea188448884a5072a0bac10f93cf1b4652f42f389bc85d71d7416d82d50d02244431087511cca0a8c10f8da31b92193ca3d86c905d60f3c283843313c11b2695988df049248ac527816d091a2482327c3ff121e141c2c388df09d3123c63042eb9c9630c2011c12105d6193c16c8e2d27ee0e543648229043e4f3c886802307961db4a4183e68047087c9e78e65221a008c8d884e9080e32ea011c2d91c5a3a5c3a6821f279e1a2c46284a502360a8c2008a4700465adc0b68f1711521eca1f3d19d07cd1b26175864f05b21a2c1ec891127ee048473286231c5a188442a886f082613ac1ca86c9079e32ea327c2eb02425d7c11442eb82420bac10f46298866107452443e787ce46a41f58f808bbb18949328e6e85d70f643928f270c164f3c17582d90242231430c8e65221a009c2ee8041072a01cc44f864900ae51d478b8215254618a465d87af08662532314c3cb1642114c83d864f035e42a485190b5216642dc2ca86288e4b048417583d9043e188416c8e65221a009c36485dd0082162c039864900ae08542e281f5204217d2364c6230c420b6488680270bce17846a88a771c2e231448d96b7042a1674702464fa1c6436c8708fc50efe3d722eecfd105d704842ee83d90ea20bac10f8e970c16372411892d504e90bae1ec87510bba0bac0908e65221a0a8c10f8e9728f64f3c30594bd0f4e4acc25283950d5609d4964823d02fa13fc1e7821f279e291c492848e8bbb0b3c0908e650bba2a0498083d90bbe17946ff821e8bbb0f6417585dd072a1e9ca6645dd82420b3c175826507b2114c2ee8751221a0a8c2328397161a129410f8e97279e52f40b680af22d51776732910d295a14fc29b816502f64a2432785dd2189193ea55822f0da6092a313c5e904510bae09082eb0c4e01041ca80730692015c11882290ea253342c3890e8c4f189c17582cf0242399488683d90ea2087c9e7860b0ed6238ca7b46278242193c31382288c9f141c175826502420a8c229821f279e2cfc70389e685d70bac090910d004e09d496983d90ea2193c1ca8359299a1784727464fa7b2009c1cb840729ee0ffc35589110bce238c951821f017a2342320ca7b084e10e453542eb82420baa313c39507f653321ecc12104510bae13a92c9047b00fc0b18161001908765c68a8a83ff19fc04c874b26220d420fec4c71c5907760ee85a10f5221a4728413d9bca241447f412180e201bc06680cb004e04f409082db05aa1a0474881ff0322227c049812105aa01c401380cd019601bc09e82db0d023a440ff81910226343c0fe41ff83020a841039255265d07f6037813d01960334038802702420b5474883a711be105416d868103fe01a41518191023607f48d0876d072a1ebc2188ad083fb237c02f8401072a2e6c7f186b505f61cd469881fd20f60f645b39357158907f66988de5097a109c5654121827a009c0ff807100de03340658069018a0dcc1518d03005e023c0498191082a07f42548e0102420b6408d80ed00be133459087af047a14c4a7090a919be428c85a90b3212e3d2c2db94690b423a52090c1fd1c0201c403780cd095203b409e80270196340c017808f03220424049841503fe01a406283730546017c34782cf2356121c263867f0e1628bc103821d0d6a1cd4090428f991a331c98690e4843b05241e58e0b0c4e0872090cd81015a067c9bb8120843b0a3c175903b1e9e087484d42eb8c3615f43cf85930b4e20fc4238843000e1ddc4269257013e3a847ad428fa13a40f47a8821d9b8a495a0fec0cd019604f4038806f00d21b240138d03005e023c0c882cf2356131c385822103ce50dcb4a413d80e201bc06680cb027a12a41b4810503fe032c013806f00e204f446480cd09520da40178095139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecca694a89a0460b149994a81951a2f4a53dd3ff157929ae66282cb1565246e48d8a2a949f13e40c84a4ba666329a15acc85157e0ad45554a4994ee0a7a517d4c12b720852505c61513c127a661289e78866282a4f0c0c1042927369a18578937b081c4cd821f081e07c462e81ee9343127c590499b840e482a4ccc0132c3d265e53b829a93035bfc10f494b843e08a405a8214928b4f3c111493d8b0216148a8493b806e00f475a492581c2092a490c35b0089246e2148cce920b5de411448ff8b12246433548e5843e23160d380b5019d0aae4628aa305562a52462c2c3180521b60f4821e90d30cdca49485f842a088a421cbf9152d20ee1059614905b141c6f4481d95aa207456282ad1585207616282b319ed1fe6554806314311ece33f88e68f5322e410047a7915a087a3cfd4f120711bae0348a8c8c9f3a1483442a78c9e1bac15382bf15ad1dfe0348a308e4b1c94bc08b0705822b1a110c32104411dde3fc9781157e0b0455447259a6a30b2324c7530c911bae54c82a917f51b7636e82bf054e2aaa36eca9105522f32364c0b52b0d19de07282fc8c9f33e456382b317d119263a882288bab41ec12e90b68a9b038412442b9a3920ae469444f3af020b0456f44ef96f241ca25cc8b9082511ce7a881531f6d0dd61e2847302a63ea47d68fab06ea3e82239cf471e863cec1ba8f44878b3ce40a98f9e865f58c411442eb884a554a147ca0716fe13cc2d080d5971e35841858d8e8157046c05593f681a7034c06a91088047008c110c327043f28bc10f41fb8d020baa057c47308dd008e011807b00d208840668317292e2d8c057804106be4f3c017952309ba07ec16c828f1c5a2ca473984da851f133cab493f716ca59d20fdc02300f60334a4b8b63062e02bc020802f09ba0d8c2c6855f00d208849e78f8f06be07ec3a588ed2e96100c29a94a3028d07ee011807b019a525c5b18317015e010401784dd00aa0d8c2c685610abe548c0348221279e3e3c06580c505460a3c34082cf05424db412482ef05e64fd49eb82152e960d2425284b9132e42041978af1275a29fc55b81fb15750cbe7f58ff11fd23cc4004c00913210a3e011807b019a525c5b18317015e010401784dd06c616342af952300d2088406582d5051e0d247f1821503ea0bbc9c6918504e90a3e011807b019a525c5b18317015e010401784dd00aa0d8c2b0835f0d560a3c2518b6508a90a3e01184ca815f008c05784d300f601a411093cf0716136a10ec4f708a9074e08d93f70322115427684f707fd02be011807b00d2088418b949716c602bc0e982d526da1ac4357821d0d524f3c716838b28ca5a5c7ff828f0cae1974175c8ad20250a3e1518b910baa05d41e2421d8b12443c8c7893883a7008c03d80af0d621abc35480690442525c5b1866104d6197c32c82eb115a339c03493cf03a637641f3899c83a7101c20084ef133102be0118317043a4db416a807b00d20884a4b80af03a64f3c3a5870111aa1b2c3688b1d049210043b68a4a83a702bc0118317043a0b5403d806904420334065949703a50816631843518dd074e9b6806900be4f3c0e990df133a101c2008dbb2a064fdc29884cb051d074e9e781d32ae601a41518401040a165c1974205850a0812057c21d05aa008c03d80690442033406580af0e961a045cd84cb02364fdc0c88baf09f2083c15040af804601ec03483370be60c5c10e936d0442525c9e780af1e5219242a684de8c934fd4124820591be2622057c2d5062e4db403d816d11d6382c9fb84cb040a02ba10ec649004601ec0348221019a0c5ca4b8b63043a09d42a2918502c2101c1f393cf1339087632482cf004601ec034831704ca2a0410e8dd907ce462a10ec02300f601a411082cf0c92525c18b80cb019a0994540864f080e367c68f84010a7613c44fb867f0a0e38e45b182a3093612943599479043a1ccc2bc8eaf2b6e10d4b33464f9d8233c493e816d0ad215bc6ec92bf03ea32bc30a82148c93008c03d80690442193c32444239992108c66b464f859e01ec06680cb062e525c5b180990c9e09d42a29533230a085409c84de8c9f1d2c980876b08ba0d4410a867f05de27da324c02300f601a411080cd062e525c5b185f30c9209d42a29185027605849e794f68c93008c03d8069066e0b3c0668317292e0994678854d049515d67fa8cb08a9b17cc11082a3279e3ca436d93f5041630ac1c583c582e620b219bc56f1da90a3e20385070546017c7c4853b244e08142788b0103220a3c1438336851f468c2618acc843b2cfc094c48f1ad9048658280ef173102be2e982a300be0e2c7bf8dab1a2e35b46d2830f0a8e153499b4023804602bc034821f02420b6416d8267043a04a401180af00d2087c09082d905b6099c10e839700d2087c9e78e65221a0e54975874d099a4fdc319943908aa157cb72823f078a1db4147423f82ea3e2210ec023015e01a410f81212e820b6c16c860b0b12188ca8e8d850c16009c2f0890f14ee07142ce412980823c9ca3a8072815f008c11480cb019a01bc03880af05b20b6c133883b0252088421295690aea0e5c2c6823f004e087402f8e990c9108fe013887703ce08fa324d0b307b219da2bac0af05b2008c16d82670252109441e44f3940e2dfc2d087c087b3186c85a423f94ee327210ec5890b8a) (q (ReplayFast.packedGroup 6 0xa1c144818798ba061c0c84b91974e095c5c8902b03b24162685d07f20f61a548414c879b6a109c6d044ad898612b45434ad7804e0ebc7628ad7252d284e5098eaa91b3321c1a840bb817623625c2cd0b170a0c1c6ad4d1d9c1247a46ca4d17883202ecaa34d0f81c21daa1d2c719074934360a98fb493f7109c4fd4d0987c22e7a081c10329b1340e22792b31a82377224fc72d093d33e621c8a30827f04fc1214959897a25621c2c391070a0e3c7884cf7864a08341458cdf82c605840c84ccb85a2134a664c4cd193b55a45ee93f6990f358c30b461f8e7e187c7284c85812a17da31ec63d27ad31fe28c85091aed31760c882f30a99316e44f82a098771b3cbb04c2d8e46470a612cd8d039d11866128461185930de0638f409863441c87a9199038e4642616d5312125309685d952b21193056697850b1a39304e28c85091a412f9638c8be4980f0b649138b208c774fd4b3a82f905ee18eca9f4c03827613fa5fec26529d120f641e82d897af515c5eb4bfb9332072a5fcc6d1123d2f9639087290a4113e60e68e1b15ce166c0c0818309f2128a5eed67527ea48f25bfcb7f20f92f5e0e68e1b1bae358a5d3cedd217e076481f446188f211848574b919dba095c7634b8f889e57845234b8d848a578448f4b8b85a6008a5bfcc7f21752de683d90b704ae4152396c7210e521cb429049838b86260a5b9cf01048d2d9e166802292fb25f4a1b4b43968643ea17ad67505ea11525b2c349133e237a5a1c43123c12bee75381db1e9d293e08d868b149e4fda421cc131b060b2c42145d795f6175a3bdc1cd1ac61b440dd8e35039a072c70d8d63003a007c3bd495383b642e2485c90b233640542338ffc85e3173417889530ed5141646885048e231c446928c70964f10a45c94a0d886e283256bc18305ed097e1b68e150af1094e56b825f04a63f3256bcff304a2441236dd4370db659d2564c8a10e012b1628e848e939b2fb42148a0492af255c57449638116258a2a0c54113992a56ab68cac81ef1a5c2bf80f68b53005c70f42b5856a5022131c49510dd057e54a85a90ea2057c1588179067a098c1cd8df7128516a6131815f25621b745e5426382be2a5413186190d021eb43a886b70562044ca8089dd02f20cf42d449dd927618da273d2b31fb9098e54a802704c62a9454a84e704c7098c0af8a950c3216a41e5875110a214fc57a45a9a562087c35e81f922223bbc88d838d0b51098e54a802704c62774552c2212001277654a84e704c524ee01386050c0e370a131c15f04c618649588ac90d7b2f2c35e8bd084c72a54013832104c64004273c4e714ae39d2273c751004e195c32e88a70c49098e9588bd5152a1d4413186b70f4a19ec33e890f13b9098e9588a950ea221445e5832100fa24e454a8751067a05dc42882190c324ac44ee87230c120e2449d84e705fa2f345e78be304c62cc24eed6311529057e4ee8a95049a1eb43a886810d6e09a470782b102f208cc958806903020594562861902bd27761108aa516862c9c56b8a950ea21adc33e867b121e2b6403492b10866277256bc389152a1d4435b867d0cf6243c56b4b43964e2a543a88b43152a009c8be8659164e08c44874b43a3661a9c32748d38e76234c13d4ac9a2364444777838d15912a9654a80270f361d4410c9499067a05dc5938aa50d6e295c33d867d121e4ac431482fd2e320e6c6fb90dd18492a9654a94990c9e086403480270f3645f41268751158a18643538b4325622f345488aa502be2cc45018bc9063a042c92d80a72f362f725a1c027152a52643cd92b1179a2a445988bd917c6042c39d959a966b27c42148b54964f2a54592c02722fa58c258ec30b155927764ee8a08942b068c13d49ef941227bc50a4b0d9af63f646b48fe4960f134c3274b01811a0f1a54ac39b09a62a5257dd23b06a52b5e9588c0700d2186456b8a0c95f30a6c14c8a770312170c80c4af783124062575cb43056e2cd2574c4291ab92b8650e8a2b0592277a56bcae115ae031c77897211dc52b5e7548f67006e2b5c7ac4ae19df2031c7b74adf811a064256bc5951ede275c7b345a9a23644442c085a895ab16741f849b1936225b2568c25704c23f2a49dd719164e10045ea46518e421672273c93b15a216e4328912b1de2432c2be85950bae139c8e8493ba1e243b449d90c295a3454489690cd127724eca474ac9a2363bbc88890c9006e523a2d4d11b1dde16a48644a1195922842565ca8b1405276e0d1819b13b513ce19e821e85570aac2798be494d729ac5ea4ac9885230da044d063208240b40449064958b12943274ac38f5a207255fc75b002e2152547cc5b164a2adc1658d88948f1a4c227484398262bba314c26f28be09da155c2ab17c90af63148a468317062c60a8be9057a30b240ec81d108650723e0c4bb18e1158e061836881ab158c26280d48ac7158c5478afb06062ba206ac7c101a92aae89d8695227d168e2d18ce8954b2b045f182b3190d2a8e5758ae115491ee63dc93469533358c1824a9781c2091a2eac5d520d12a063aa926491f71634a1c41c38386087a0c5c18b1ae20b0468448f7ae5a00ba0f5c1eb0429193e54a864f073e2a02327c64f073e05ca0afc8f711f6280c5988be3179e057c4c54a958f6601a41cf864f151b2f4c21b8a02951710a45eb47b3aa86) (ReplayFast.packedGroup 6 0x3fba2b1c5170ac604024dac16d23de03ec4da49fb80865aea4d4c3251a4126764fd89a8815f12940574107820e267206dc0db2d8d0b061608e6a9ab7184c6d14d3b87d637aa1e6c2c9079907ae3088fba80eb0c8403a40b9817207aa27dc09109f533560db8cd4978301a45e04a5f836a297a445c01311150f6e1e583da9a431d347344ae383722b8a486c52f1219344625b91f69113068444441df8976077a38fc74b0e3d1e6e013879a98ff31fc6c34cf9854636fa09ac223018204d41fb8cf78836257209ac135072d32169a2816b026e137a538c83b05e12986538843914c12ebe98586cf274a137a5bacd210ac24aea575c25d165647aa53cc25d281e47aa4ffcaf7149127ee1648d3a92173f7448581d71f792576ab193888c3f1d3c5ba4135845204d44ae80c1004e088c30f858b07f60d6c1fb84cd279e5aec16689ff1156368425183a50ce2190453c938913f627924ffc9bd19f2549230fc0c112ba088c9e78a79026a19c4688822906424e244f285a1059627fc30f96d1074a01d4a7b910d0735187e3a785eb0bc60c8425285d3004e1bd4266852120da17e4166861f0cea3daa4ffca791a22279416593890b42190483682cd13f73dacafc8dba8d3f0b2c34f491595d629f2455c18103123212338c9ff087219c2431cc1502b2055c797467193f627fa09ac229035213344ae84a50182009c45582a3059a2ebc1fd839506b60fdc442816d23de47f409a8db700ba245407684150376128c33883a51b764f24320938919ee56b44318f6a975f257411484cd11560b340d4832101822ebc442816d23de47f41ff813502d624542e18d5b2e952ebe0608535066e2ebc1304dbb9b9e335a455c95d0182009cbbc885104ee3bdc111871901f622ac2c583fb04be36ea455d3cf03520c845d7888523fa0ffc45594f69ba7495c924972a9b7747f46dd4cf7a71210e467b4dcf8872289267bc9df1436397c5154acd86262f8a4aec95d19ee08a4678807d159a13326e2c4cd2de6237a566c2d711be088c19c8acd27ed36f61838bce92bb33dc16b8229064206a4266811b0d1625740b691ef110a0da46ddc4a3122b4a7419b874f1229257606083f90a6a14c419b895d253a4fda4aec1a912ba347c9f68249082a237c8cf4cf7845233dc2668dbb00fa09746784dbb864205b48f7934503525de4428893709be0da477b833704461c6c10a81050492004c91b81d099ef08a406083f919ee36ec03e825d233d36ee06083f919ee0fec190919f175e09726dbc8c902d5343e68783fe9ab759fc20c4d0fa546024cb8c9413279e405a33bc2470cee091267cc3210bc65b443a78d4e99ef10540bd84130e360cf2678cc6f0872286260acfd7223205547b240d981b2128a121c0dd048518f68f6912e8487503c31e8242818303046db82290182542c2668c1525920e6a60ac5f30e9e0c8448c8fc3253a2ebc1d291fd09452ebe11e839a92db2bdc14e468d8b8a576499d4187812e2f52060c187018253042c58396830f061c13a8baf28c224642f980c1260e08a43a782cd04460ce4105820905e2343c346849912d903060c38275175e08a416680c114cd09869f68cf081830c84a30891904460ce420d80c101c223c413042f185e20d42609d21314150d1e1a38433086228a25d7c277030d2de600a93c6920b2c845bc4187830e241403e41878be624645a188df04ba299c16b82db050e0a243a7832104460ce430a80c1030d2b7e2e2933b2b0e2a5caec49db8342276a072c247048a03949534acd864a2f742298baf041239024f0c98315be551a4d5cc13182924162f982290e9e06a4b7c8905135605ac38189832526299a4d5c5f304525de416b874f0442088c48c950d0dea33dc4d595691fa126ae4d58cf9050e4ef466f490593c20b5c48247c18f82356c56649e1a406347c0b689190be60c9448282db035225740b2854d044604dc26f8f37051a083c4224905920a17ca4e9c5690d0a045a130d4d92a8e18544f0801d03a10976130825d13a63e9a12ec25d04b63ee2130d05f20e209847d2472d8e321cb26dbd50b072d36d66f382fc84a7094c87e4aab955644e26d5d14f228e1a548a54b9181c2090a521d07b2b3e3ec24facb912d3521d643a89f514860c0c5004da59eee031c7814d67802e010c6b34da1a90236764be827487230e3c1c88f049b2b18442094d8f96ce0b624d1c1370129241e2b489a3120d33e6192828911452e5e9eb95e4947728ec67c8d18895b12b45cb84b1150901de02b80769b1b060c6e98414817f106c05f447788be11dc8b84d1d9c1234724d9c9b309fe072443d4d21a9c204ec6904d898692104a6c2c0172a6d360e8e390930afe423a191c3231bce30aa6bdc18308323b0a6bbc1a9171135c605d84189adb19d4085953a947710d421b8a3a9ad30c8c1214d6590f614126b0c02f01763872698c23123193326698816c976b332416b48ef91de091259ecbb5167935760d484a89ab713146384d1d9a3a10c48f34d5181fa403a6a7cc2d0a41350613296e483ef15540fb4d35a43e0b62698c10501b605aa697d0570df61cb2694ccdf133126766ce899c9a4b46d433540bf882a104c05f96ac9a434aeca708569128d32e602d828b1971299e5338a5c9a3f060c0bd8164913f0234a5e4385926e041444f80dd05410dee1c2837a98bb))) (q (ReplayFast.packedGroup 6 0x1914ae0955c9d2309649344e8b8a6a05b250fccb50872287a6dfc0530185255624d8dbf10a916be0c1895483d707ac2d74e859e461df475648d985b23a2c12544fb851a07320cbc2d309a5056e0cb809702b50a2e145828d032213ec46c406b80d64abca504e6f898a4be26d6c7411cdd36666d68d989937326cb334e7583e607bc2e693869c73069c0b580fb01fa2bfa70ace151c7232b2739ce7327f63e52739cfef1eea05548b94e6f8e8a33a2735c02717363f8c4848a6897f31d2cade8bf914d139a672a8b509cbf17c42e187a89a4710b421a8d22824301a40904e55886a2d72720cd831c8240bc0248eca8d4b4eb43524c6198d2318463993d11551392e1ad897e9c833bfc83987691d9538fea1a802e9c7310c465a4cc79dee549466342e385c643446938fd49c3b59c484d4067834e019a70ac42d1fd9381e0348e0719d1376e2108dda993f109c6478c9f25e62d52708c0691b661314582488b911600ba703c06919ae329c6418abd19d619d40cf86452911275630d89d48473009411c84de8f03480c3c08defa4061552407c287101e06426ded5b5194d326e2138c9a928f1e5c77b8946959357745649490806b00d481b4db18a9a0a82660c06914f532fe24b8db0995750f4655415d908a14e424a815c8ca356f43284aff95fe337a646ccbf191a33146608d6b197936d629d898f0a7d35a6ac3972f0f010f661ec90b299631aecb9a866c986747ac5f94c31a252457c883824f186127ae4f58c32991306140c18c888847108c6584d33ade648da696d54f25a231ca693c51d0a362d82690d05b218132260718c889a07052c46f8d029a232f2c6de8b309a074b3ca484cfb94de35bc5cc831119a210846284cef8b1a5a12663c0271b692ffe2138bfe969352446348b4925ea318246ccd0711b132e610b8de9267532de690906a9937327c5aa8303191d32266d895e11c3d30161078dee901f023c177880f0a992f0e2c68e2a976b1cb42514bb198ce109c637495b81c2256a4f1d21913c5052e246814a959b2d441868c9a94f329e44c44a978d1a54924adca972bc2187a2d1c95b196e56642d1432b89e20caa564cc89060e2d3a50ac7210e2e28e2500ca01217a160c85f4a018afe15f486046d7a34210c460244fda8264a8c0fa86d709f91b86370935093d710b4b4149e3847615e24cfc0cf016a087a4adcbe12b322f4a3b5c58b29811c9e5e1843123a91c063938700834b06943b54955831203ac05d48f1959a2cc246bc48f18ed1c4e2b381c5281a07d438946518e021944564448b891628b23d0ce2d11ad040e68181028dd3328c63b8ca50dd232223b5c1a313c5187e6b4899e88a3255427f41b184423922032c1b100ca1ac41cb4065836201943a5876b072e06c41cd802305a2187c3ae8e6500ca506c35587a104464f3c5308b3f18764acc22890e70a5e24623d0c5e504321884a038d3080cb06c41cd80230ea601943b5c4c72c4901960d8839b00461d4c168861f0eba3994a0d80650f4223c419b85f304464acc3b5846491e3188470f8b3e8f432fbc46f899f0c423842032c1b10736187c1cb80230ea60b443ae8e6500be506c15184a50d561e8410c862100ca387c4cf846511be2adc67d8cef1a5a28dc0ce81bd28164edc99547a18eba399419b92b3048e237c59f834a80cb141c10c89110c421e844cf8b3f11be33ec6778d331a5a28dc0de806514291dae1fc89ea8c6f349c2148a368c3f06c4169853d80460e6a0d8c397036208a429e8223004e381c9e78a668a7b04d40d8c6210c4608840d88589004e14f42ef85e90de2148426696528a7b06c411086231fcd0dd6247895a836318841cd8375036217942ef874d004e14f401182d70c3e1bd470b453d84420e6c1ba81b10bd2015c58789110c6e21143678023221a399416b8d7706720864aa38147082632e222bc2210a410dd61cb81b10bca177c3a68027044218841cd8b6705b20864a0383339a9e1332130cbb1085228020d8c397073639940d8936d04c20e6c0d88023043244349e38bb484c30e6c0d882d70046086488693c70c42188c19c822100be0a8c997828d050a015c2b494631ac63fec46f82610186293c6388c6918e628646358aa91692553c39b81971a2109862b4855d15ae5daa0d8c39b0046443419c82211cca2d9c0d892d3007e150c9ec80db020204eca7b9277079e2acc6638c7b198a17ec65e41b18736008c10c8b67280e44349e386210c460ce41108e651ce209d44788333121e551c130853d079e06c483e837516a50cce3108e650442188c13a876b1ce20864a03910d278e159c7dd859d08ae1c849de82fd27ae4a24ba58b3f16ae0dd41994b1586420b3458a4e13944a27c450d8a2d145657e44ef4e098d121cca703c33b1c1209ac7034e098b120b5c33385e3243e082c1078bb49c0f16241338f1d0de2178cb1d8579099a1a1c3994aef803e35c256dcadb15dd0eee1dd8ff69c0b22ac81c4deb8036230c399496d8d0225b26f1c45b1f5d373e0e488b091133b7ca1c8504838f071c7ba46ef8e7622243774dbf86a216744684da3883a28d25dec105284a0362109c21317792a9e4618aa688d745e48b7846b1fdd3686b9382769b0f07143d64d2192a63b5a4dfc215137e25d2046c08d1d89071e7b18f611f26071c7c540f9a2e645bc7ba916901f2) (q (ReplayFast.packedGroup 6 0x5acc8c943998dfa0e64a3d94630b7e516c529c589169e0ff22d4ca530866364a24dcd1729b10b1e2d4875a857b2f9424d418f831e0af41638a0e969f17045d14b4d804a00540f389749697054c09b46678b1239fcae38ce70ccd1f1e3e3869a968f1714ac380cf0356087a59cc58b07ee17c259ac58b28412cc634091bc95bf0b4410f4ad180d2280a4eac0c713a92a86126872f11bd25be065896e94ff29fc189831117cd29fe599830f167121568df802510a9296e1a883fd26d605ba129c25315a244047f24a47894a5ba459049f19f4a41842349066817702ec20a49cb80ce26be0d3807100de12a2380c70719be47cc380497f8e325e4a46dc2db2aaa0b62465c43714b5221e30188179b52589a407c97504451ff665f81908b9307d40f785670b920c9c21746ff94ae1bfa398c7290e625b44749966c8a6714cc367874f0e051a8e55487fd18de203c21c8431084e28646328c670d4616845e546a3816e19cc26281a10e82221c351805f10d621c4b238835026e232c636480f8d1e1dda3fec069143210a42198c6718ca18243398aa903421a3c40c8c730eee38a463447fb8ea209023dfd06b19a642e23c2d69b0f1a40940ac81368ee72b7c3a2c80f0d191bbe16d8f8505a91b1e969801d00a6015c26f82150e36214235bcc5d16e5156e0b68e73026d11d62ad84751bc5156e844845f1f51155630d83870bad0d76b29835c8a87444c88a91190ffa4442271c5551b61125e0c081a902ca01540c4818103520c843d580050a850fce09892e486af4a9c62841b38c16571a0c6c06900f504de0c68b51026e0d5a0c6ce55026f01a40d98137031a2cd2154c10b055222721abcb5d0366109c0c68b5484831adc312867b0cfa243a0d9cb5706ae2d7421c89f1084e2d540d98b53026e0904283850916b60ebc9cd4241816e090420a435780d2182459a4241875e2d6c30a971907660e8c53f81a1016e18245ae874511b612f42a7882f10424cc45a6824100e201bc0668e3e84830ebc5ad860916ba1d1430a86110c1a0ecc1cd9719074629fc0d0872311b60d641ad8b570af212f42a7882f10424cc45a68241005e01bc1a0d32505f904de5a88e69086e04da0c6c413068206345ae84392d1227c21a0c1b316a60ebc5ad83b111b60d6c1fb8b571ae2007c20c9689279e35ecac389f108722d74b18881924ca2d7c5b087550d862d3c1f989af0296272c5a6418d80d227c421b81b314fe2d441cb8069166a18244f881a316a22d4c2528b3100c6104c1d183af16b606345ac84c716be2d5c3a082cb0a12220c2478c79106620bc5a793ad0f0e2084ba393311696103c5a6418d80d22cd45a98967168e0c7c3048413075e2d6c20c818d014a27c45988063094a068c0869397169e1d541a08b5f05964cac3c187851032499440b876510ba2d849fc85d314aa138c377434180d227c42528b31021a4e5c5a78755090e2d6c5a9963116ae291c2f483f91a4e10fc85541f18ee647620d9c43108662d7409bc06913e103ee0348d6f160a36cc5cc89890e820d5a06bc5c32eb101466c081ab06422a843c5401198d631cca8a8aa8800b0cec0138d81064203ec62282d3000a058409b813b1c02134c73089a50e522152002c21712fe3114166940704d609941268d81004e03ec4598487029206ac19080c50a8a064403f949706e638bc24b83951b0600140288f451e923cf40088f3880a3031404d9051210a42248188011acae509a002cd831e02026c8399051210a424c844908f206206cc31580d70682164c02892570ff61fcc3df80110ab61b1c00285b105ba07c48224f019ea63d0c2338f489c5f25fc19080fb004e06ac2a2816b1b0222cc0c88e2f1889152ea5d8f010976152a780c54b084e12f458f4e2f82120b4c07682a31e025a2420a93351c5e0264a214f018a0e330459d8cce988b03ec6c0810492ff360401380fb09f306ac4bf40fb8676085c37581ab064201a41b480fb01be037405b80cb27ee13e416b8f110d62131c4fa8988954347bc03e46eb83560c846c086eb1e020402375caa10dd638045e94aa19b0203b419082a30a0e3c0c1698aa101f62bfc0848c3f97c22cec5484b418e8a558259dc4c503424c4c0924aa19e060b4c1668d8103560c84151806902020da405b8b3b154231145a08c3f2b4e300259dc74500d22f345488df30216566c59d4f119b02509491382d72e7a0412781c1ab064236040828f0186d202dc778c0691cd93bbe6c081ab06421e2a76ac0692d0d36066c0803f00d206ac93f8e6c9d8f0b4caa14d81807e59146c0803f042e004c7638ed51dde38b403485a3165242ca777c1cb1dc736a45cf4ed59d8e360401f821700260b4481c81cb03822e7a763cd810996360401f82170026134c16982d10d561ac40e584a324b227d467f4d81807e010c1cd4ccf80d2333c2138ce899ff01a41024c1785a2008a5f5c0690e4d2bb603480ad058a360254dcaed182e2a6c15d8bea95873f74b6147639586180a221c763071641a48318f3f205a419c221888e8ec7449c87f90cb2242449467f87629cdf01a4a5d8e6f19812a260348a891981311e0d081230f0e20cc2a7827b0e8a311a575c24d15d5350e0348b051ade0abc4d38d429d6b19fc4dd4eafa28244a48a1845b228d3ab603d864e9d57038c9ce49e1882610640c489e09d53) (ReplayFast.packedGroup 6 0x21ec4c18d4c83c73d9487581e3222107764c292a6824709c41cb84a500de07442cd85690396085c0658757279e0334b549419036a02ac038805f00d2077477b9461108a0d141ff8b891d8606449538aeb021218a4a48812283bb09c41cb84a500de072c10b80cb0eae4f3c05c9419037606d405580cd00e2017c5f584070802141c76188d70322042417980ed1f9e333c61f85350cea077470342f3819a01bc0e593cf01961d5c05580b904e22fac0e88569072e50640da807108023b0c0c88cbf099a17dc2038069135e2b0c6da86f30df21172138c0ab017207f61ca8c0c824701a466087d5149502e6a0c80cd019601bc03880b90ad2074439581230cb214da08bd06f1e7e418c832861b1d2902e6091806900de033405596a900e202e4b7f821f084a045ca0c81b5019607f4b5d8fcf04da03840178db504e21a04119831510f60244b3a93f705e60ff4473855a85e71c5c9508a391e0e1294adf85491152150a138c0e1114a092c38b82f3124627da0fec1232dfe01a4212821f283206d406680cb00de01c46db84a906d207f452b826f0a6e477a0fed41906d206d44648545012a19841df83651aa2131c1cb412380de0334b5480b92dfe045ca0c80cd019601c43c589af0296318208bd4190e962d448c984a50e42295c36886f307ba2e245a440b980de0334b5494190156032c0388069049a5bfc3c589af04ba02e43a58b5123260e543538a390da21bcc82f8549080e216a05cc24d015626bc24686a51fad02ae15180b92dfe02aa089c1132afe2cca089c0ef2bed02ae05c82a3019a4ad401380ab0172085c19082a3019a032c037807100d21ddc15a8abd081e044c660843104e229aa055c0b9054603340378071022e0b2c15b80ab256a1ddc10b8321054603340658069004e0cf438b871b0246303c5fb81130862302421382711815048e0138069130a103c17e8c012e3208045ff40ab8172045c26282a32da602ac08b82cb026e02e419080cd019601bc038805f00d23804254850701da337c0848c468157045c16580b9054604bcb69812325d202aa091c30b17c502ae034811705960a8c05c81232da62d0416e821706420334065806f00e207f415a81130d16046c458887f015507f61658c4306360b2c3628bdf17922f6c2fe8898824704bc16e81170596052468882c325d22fba08bc069022e048c0fe8c712f022d046208385897a49bc26041fd97c20a8c05c96d302460b7410b8321019a032c037807100d2009c1598ce903fa356408984311ba209c42138de083fb01a4038806f0196033415180b90642085c08b81232da6009c67482dd06161ce415a8113070a29ac9f581fd19b10e1605c8217056a048c16e82a300de01c413892f88247045c05c832105460334065806f00e20e1463882ab2f02247460889850322042408d8123256a3122091c0ef032a017c76d81230f0e20cc4c54385856a02e42078c9684e351441384113804a17b40898b0311621c646124271805e35841d98af72bad045e5f082a32f02045c15a8a4d11ce13341eb411796be0a8c03880b9042e501c037932f0b3622c401289bd064203346ae81170a6d07f63628195025e14a43ca41fb9b1610c44e040b98ece0a8c06680cb00de01a40138221043e02e43a581fb124620741ee80990cf62c64138894b01c226c412540b980e201bc06580cd004e02e40fe838504420a8c3d6802f06d2038413647ad8172087c3d6809308362a221c2c0270546207434083850952052c2dd47ad83fa009c10f82a3019601a44a585970c261e9447e82b883fb07f40c94237823a263c93a41fd804e01a4212821f04420a8c06680cb00de01c439581c5005e07f43d6823727ed1eb6038802700de033406582a30e5600bc15c88fd077a045c330868100d251943d683950eb60ee44d18af71b6a04f42ad47ad877a02e411083970d5a228c683840115d907f615182b900e201bc06680cb0e561eb205cc02705460334065806f00e2064c05c872b005d02e605c821f00de088406696a91632064c0348425019607f40a0831505ed2c6601382a30e9607ec8c98b19103908de08d887f2e7507f60c981fd004e087c9e7802500d202e4212807100de03349cc823726522d5c2838b3d02ce045c082423780e201bc0c9823701712d5e0348f5716a91eb61108536846f0a8c0128221019a14dc15c40b9843e01c415180cd019601a40c9872b0f5a4f3c05c8635046e041412e8bf281730a8c0138221043e064c0fd8a4d00e201bc06680cb19421cac03493cf01721aec3d292b327320e544a58b4d01262d5c200890296af01a42f98d0f0a0e2d549948f5696ab53ec60f40b9804e087c038806f019a032c0c98ca11ab602e433082b8817315e445680b883f71a048de86570cba07ea138c221019a032c037807100d2026432f81ff129624cc017836904e1002685190971e96002485a445fa156117c7d94aff9b6a5cb429f496d846e274a29bc26f04ee5aec1488aff1711045e06680cb04420da413482a300de01c408b821f03260efc3b3411785460334b7f8217067a4ad438c82b51dbe045a1dfc027005e09a43308e0f12da19646c381010af22e241dc83bf0a6d2d4e10f932f256a3bda499c11d12c513ee39087191ac613ea181c74b12650c065c2830316fa0c045b6430386060c346804b51a542)))) (q (q (ReplayFast.packedGroup 6 0x5c6411b82d701360d2417942378796008c0138321019a032c5f584190c1a3634391809903220bf424b8069026e41ec21891f4824701a403f8d5f0e4d045e00483cb019601a408b858b2b720bca08bc003072a008c5b3830100de002408a81170796009c10b80cd019601c43d7823705e61ca41dd81228603008c145c321019a032c3974237872a002408a83cb135e14e42ad412380d234143ad41178796008c19d82170642033406580692d524cbca03841928c20a2c3d741158006008c763800300460e5408b80090796000c011839506760c8406680cb00d20b5c04d8349083209c455086d6813701c400483cb241100260018023072a009c19d82170642032c037807106e6026c004811703960b5c09190390cfe1c2c3d08e610302045435a86330b1a271c3ad89551e4a57fc11b4123800601bc1ca837300e2026c4738008822f0b4474c400980460cec10b8321019a032c03480090b16045cb548b0f280e224c72488450ab5002683d90b31e9601a406290b507b23e64661800907ea42c208bc0690b1601fc6af8cb32a4a2a5c3a2895a8137000c0118395042e0c8406680cb00de01c4062837316ce0b4c0e583010136357c08b9543001232cc04e80030046085c0378b670396009c19d832100d2048a180c00300460b4c1ca95432165048ea9285c50246353a138c5870d6d066e2138c668247162c5e3411786b22faa05cc0051f9d02760138e8f126626144d897308137000c011839506420334065806f00e201a4aa18e4d07ea35dc1384083aa4a2a5c133877281032c3c9978a391ac5000e00180ab20c5003ea2a9040800702e4055902d01563cfc04d80ab209a000c05c80ab019a032c037807100d20dcc00781b70b8a08840408083072a162ca6085ef07f62ebc042809d0f7e151c834409d9abe01a447c9139228e37cc205850918710216b59832c81073da414b40818b8a06dc049971925462cbc01793cf07f2038ca67407f8b862ce2007c0ab208202ac82f8085015603141b982df00fe003c83083e500764e542a989c280ff026c05c80cd00d2048c17c8bce801f01c4001809b0172009c2c58af9019a01a409182f9192a31d40de8427189a282c6474003815641bc0018395013602e405580cd019601bc0388373209a3cfc1f5906300fe40b4836861b0afa34ec007906880ff40b4062906d1c7641a48208117036e024c017836901c63e944a89066801f1654424884b000e1d7c0879256800702ac79f80ab0a92026c05c80cd019601bc03880c506e60204041800300fe021c04e893d06a61fbc3bc809f001e01c403780cb019a02ac04d81b7005e066c1b4814904da0c044c28f252e62085c0a5911c8603152495181ef0802444c10b830085230c7418c8c76801f03340658081036e020c03f802f010e066c07183690a92000c007893d06a61fa442687e510120314832906d20de27c483391891d461024223419ba8a6399a04ec0ab20c1020e2a48069018a0a44896912b21960c542be8595010602743b887790ebe200c42985a708763a848c485d90d1e102489185b10dbe2fac73780932e3205d410b8dbd05c5020e72181b70a9200e47ec836911ee330a040c549018a0204148912d21fe43b48958d3b1092485c1f69110810301a4062800300fe021c0418081010a397487890c31cb6411c87690f30b0216541a984110c3615543f38ea30b6216d42d980270ebe066c2048ec3005e169c0c893b30e8204242fb8d5525190c56896861b22550a4649e9394813702ac06680cb00de01c4034809b062a0a447b483cb0ed62ee2148c09b015601bc0388373052241b406580cd062a031408b43158372514c0498ba48523026c0dc80b901560334065806f00e20dcc11080e1005e024c1488395057b3cfc14bd061007641b4831902d20ca16041f74291813601c40dc806f01960334055822101c200bc04780930b8a01a41cb858b2a4a53043cb9675057a24cc53b9735148e41a204dc0b9015601bc038837301360a4414b858b253e022214bd061019603340628e3b01c206e40178f3f00fe00ec836858127250a460558f3f013602ac1f483e5079601c41489061072a21048a34291813612941cb8071288d07f60348bde813702ac04d906f07d63cfa0f1c61b20dd048e38b8723067a252a04dc0ab03720334065806f00e203141b98e3b01c200bc03f906f024604141348fcf037238ec070802f20de078c6db89a3280a026a0f1c069198605fe30d906c81370524062807f00d20fd41d996c32122418404d8f00824741b479f817f013a41043bc88531a7502e6a0c80cd00de01a405c8425040e26f4a5c896313360cf49978291052e1c5c2b392052af102e605c80ab0246078c18a81fd080e10047fc8396877f31c43518c6a86cb5a245f5431580de5aa406582f380d2106439341e3824602e4a0c81b501560334065806f00e201a41b98b53042e078c1ca858b1c5a0bcc2f985f103ba170c57b819111920c545908cec862b2c8442d911685e70e541fd8b21171209c67e7855a83c701a40668b53038a085c0fc96a9283206d406580c504e217cc1e581e305e636dc52f83f913450bce0a582f3130a402a179c28f20d909c60da80c504e22e2457a81e303ba216c2f185eb243e15e4b158aeb292109c60da85070dfa21143458e31052e0a4c0c8826f23d6) (q (ReplayFast.packedGroup 6 0x8f68f684632249061638c87210e52296a0bed2c9020b00fc082910d1cca4b5411e91ef02fa0c54121821f063217140f48184863347bc18a824304524a240fa813911e65b949e1941f2a060c642c48d0f0be90c661ed84051975090e9a2824303e90c5615e88512b561c6c40742bd8452087c3058214830b07d42e68243045210340c242438ade157cbbc96fb0cc906160138242820b08f48fe817d007e01a400181a7020a548c952840707ce54bc14c8003030a2b648ca418580be5bec18a4105847a069c0b5813b0006525c0be803f030a53dc08296d30be50616001897b0e365bf469f4105847a47f401f80032a46069c952952f053205ac09d8185292e05f4a7b9017079e2b64082423d804e05840b182bd047a000c18b949705e708842a2423da8ee08f215ec069044208f2121c55f0ade1244332417d807e33bc001807300aa014c0be8cdf2a1a090a0bec03f19de000c039805525aa23cc14c910d262e508c013817d057a188c31085e10bd208844e88fe6857b56ac0138f271cc2534c590883720d105f601f8cef000601cc02980551cca4c5c2c6947702fa100c114802710a25de4b7d81a9110a1c6c33281911ae215bcba5417d80060af2082d1fd020a0e5c0be42bd8452088c9a286c682fb47f401f807900f6548c32a8139027654bca0f8eaf0885041601f817d062e01e403d94a909a6132c082865509461964aca417d8b1200fc00182bd25aa1d7400682f3090e133435394990cbe1964356821f036605f215ec003047a00fc039805325aa009c1ca81a9057a1d741798487099a1984353865f0cb21ab476283191146087c0d982310af10c6601384070922299a15ec32b000608f41ca803f00e6014c02a910d25aa129402f906b20be2bd40d48149057a0c6437386e522a90af68a9837304524a2483884790dca0d3c3f5882b0a5a135480b82bc86570e54830431981da101c3808d7d2e262c5a179c37320da41842c09063205a374c79f42438a4a51da11bc069160a35bc6a18f8283bb07649078e8882571e84229411788ea5cfa071ccbb0866107451140e187be4904043942e817304e412182f68157075c819409d9f1a418204ac06916a902462c583a081075484831408180d2397a038c28d09f6085c16c406f9e1e252a004c3210171000e001802700460c8406680cb00de01c4004808116ce3f3c00281bc8103000c0118321019a29b2004c1170012000c011833b064202ac03489af026e020c0408091066e2464365870307f202746af8094813b026473840918102020c001802700460c8406680cb00de01c404881dd013a2d9c4928274813b000c01183210676032c066806f010201c4041809d154226bc09b80ab00be0bca048c081010601a40018023135e04dc08b833b064202ac06680cb00de01c402f85f30122027455082f2813b009c070824904e2261499f409580d2008c19080cd0196017c17996c315422f7459f40918102020c03480030046045c004802706420334065806f00e22d9c13a80e1124a00bc4c28191012a4c744fb83f923a61194b6140818006008c08b833b0642162404882d3178e3f9c08b800300460c84048833b0b122f1c73882d300d201bc10b8081004e1bf409595430e4e156c2f18332812301a4037800300460c8410b833b022e02040048027019a032c03886670de21bf4048802f01c626dc04e812b29ee1c9a095c1170b12009c0658ec4813b18bc32b8ff705ad024603480030046045c19086670dfa1624004809d01220ffc2f883bd0e4d027603480030046045c19080cb0106162410b833b0012025406b83b3072e1ac46924083822e000c0118217064203340658069013a162454b863501050276066800300460c8408b8217278e258c012971900d226bc09b8009004e0cec065806f00e204ac143901f013a02ec4ad82372db238cc1a84237822e000c011821726765c6400480cd06424f1c4b191d3045e171401383ff0a7617ac697412b819a008c1908217278e258c08485c526765c640f080cb00d209d434696e5240a2a845548c4b0be631b4391819507fe20a40988c671d361ee208bc2370006009c011832101560334065806f00e2017c0958b8b0d620b44263878b135e04dc1798aa101c2045c5c842f380d24f7c637412b846e000c0118321019a032c03884cd017208dc038806f0196000c011832102560b5c00482f30802101c26682172e32072c013833b135e0c646da83b9013259bc6a743198006008c19080cb019a00241798401080e01c4037833b046e085c09581cb05ae13344d783191d5604dc1e5802706e600bc2fb89bb03222c0c3948d7b0a7616c436f84ef1f82458c23990808633009c2c782750ca2038457f802e85e7000c09582d70046085c03781cb046e017c18a82f309990c56034896485e708dc0048003004e008c19d8321019a032c1f3876d05e60264b378419185a0cacbbb42f38a7e00146ec412b846e002400180230676085c19080cd019601bc5b3831502560bcc3b6412b80be01a46328cc317aa3314559812b19790c560018b67046e0024011833b042e0c8406680cb00de1004179d719099a3274b548a4e846f00241cb41bd9aa23f3a08bc98513ed04561e2902e813710043b68c7b18a606f45ea40098006008c10b80cb00de01c41ca80090796045408b81230f5e) (ReplayFast.packedGroup 6 0x6f62f58d3081d310ec10b81bd03ce082c10392a30402326c074969a83cf10ec193820b040e011407486d103ce30ac95841e78876085c02280e9264a236c10392b0837f3eec26640ff82360b62074c0030876525c26f8317019a085c0118045040e082c05a8327037a0fb404a827701d23c9407f94a71c8d03fe5988bba81d30fb4001843b292e137c02286d1040e082c0a2800306ce080460983f921ce134a04ac1b7012a03fa022c43b040e085c19381bd07da06dc02280030046525c066831709be03a42dd814b012a09da074c43b008a000c18b80cd292e0cdc2f9821704160c9c0de84a507da174c0748b3d03cd03a626f8023036e052c11c809584de0bbc2a24045808a06f421d82172c3a0cdc2f9820704160c9c25283ed0ba603a40df9025012a08e60a58443140d079eb0e80959eae0254611836f263630720dfc1bd167a06f421d95250b1601142f98d4701d20cdc103821704160c9c1f692b12d3608e40a540e981d201140de843b2a4a162c19b85f3040e351c0df8b3d00fa4a746a092b0837f01142f995250b1610ec6a381e701d206f427e93f881d301142f983cb2a4a162c21d820703f2031485c90251dae03a47af838d21a903a61c98049257a06fc3de8f80808b17cca92858b0876081c10b820b016a06f41f680c50a0e0fe441483ef0a76011403e851709be3504958839b12f101161038217008a02d425281b7088e079c11796e501d2222c229444799365a6c5ab444384ee08e613a8239046623621f7c3f90006525c26f80cd0006525c01183ef1e52132c8c28717028a08bc7408277267910ee5a385c500065292211ca7f18462fd41868b448843218c60a8f6d02a63f7a0fbc72d118613420dec5c5036e069c0fb9307084222bc0f9933b2b0e49f40c88015003a4aa49e192a5126e472c11984990379108621081a70b8a4f9a210c3ed03ee085c37d88c507df000c0118a7483ef07dc0d385c50be60cdc9f380b5034e06dc0678003292e0c5c26984cb09be382c75a803f1bdd07de0d381f70b8a4bec06741f780062de42e284cb07de069c00e80b3023207da1f7c00300f10fb61f685890b8a06dc97d952507de1046762836687df4c1c4f6863504161a321f6c5890b8a06dca9283ed07de104410582171a6910461f785892a4a0fb47158a9687df0fbc2c4952507da1bdc37893070b8a06dc29084058c9e21cc26743ef8b12549437b96fd0416087a1f6c65f036e16243a585c50de237ac54b81f3004a588456f83e7ada6087a1efca9b1382383c56c43a78b1601fc3d443678006074e03481d309b50c962df861683a701a409ec43523f10486090813d0012000cb7f80691a86369c26d4121824204f433f800900d2000c083832502360a749fb863f01d2033406581d2827b048409e8e2d046f000c269413d800601a46d98009160a136c4d382b71b4d0026090800300d22c14062800906ce08dc6d995f3102e1ca409e42378012000c0208121046e548c5264237800650a400486bb094a048433f8f070ea61cd41b1856100d2017c11b80ed04ee29e21b3c00300820d9c090400980060104090800906cf046403c400980060d8c2af94290082048403483670d1619fca548da9093a0e9c6c780cd0196002410b94a51b390e9e4c487a10b5a37321b3c0030082048403495f30942128c5c584a5284a26240658405004504f6165897881f7384407d412787be321a090c121000604f46a18069160a35bc1648db30576262470783ed024e2e641b383df071739f43ef883513150d9e0908003027a01a458283671add04f610b800300d22c1409e8121054603141d38db309a20ad4165838b12f2010439487d11e690e9e15196fe827b000c0348b0502420a8c09e82cb2dfe36ca09ec0031da9049e090800300d22c1409383a71ade04f4b4343a780d2000c0938121160a0d9e1629686824f000c0348367024e35ba1b3c069000604845828e6d027b0afc1658989293236ca093c00300d22c1409082c500d210d45884121800601a40908d6f00be2c140cf812707da4b5c995412787ce3662090c13d01da01a4001812113122c1402f83a705a636cc2688b29024e136c2d1878907ce46dc4358367096633321d3c06900060e9a09ec069000604f41d3c3ed09960e9a1f6cb0507c212d41f343a7a2920e9c898413d80d2000c0908989160a0b4c2688b291b66136c2d1855b07ce141c3398804824301a40018121160a03cc21141218006032c0348121027a3f847ed83a786fa136a09ec24d03560c843974121849a0c04090833b00d2000c083821701960c8490188eb07da2e3c09e83ee824309340d58321000601a409080cb074e0fb40e080cb080b085c1f7c753049a06ac19080692dfe305c4ad89490d62237a1f6c4d11652168c80e43e7886a376a1efc421086a377a1eec1371a4e148c66d43db8b16431a1eccebf070e3ae21e2c00307350e361c685810789013e0438033018e013ca5943c58ed2002c41243bda69e48fa087c5930fe61d7c087836a827f4964477822f027d0eee30485fe83d7009c0f543b99fc200e47b743b3ae3e42e21a7c34f09a10dbe361850d15050da621b9640869f48dc5718a4c866705b409b404f8fe2001c025840b009e0dba195c5f717690c662f38d39121d090e7e38416847b08f431e914e847b08f48a184672251))) (q (ReplayFast.packedGroup 6 0x8846f846c384421ff235bc6b714b2265235bc437132911e623d84788d4b0c1c7d346a3867a1a3635887068d0b03949674683838a087a33cc19f16f519beb569688829f04dc0a78caa8ccf166c6e7465584425164061878a8ca3095412b8fb88c7f47ecb48463d8cea185c90e8e508c2f0654aa445fd8442060c1048d688bef03bc7d345ed986a500c29542798f1209e22edc2212371176611086668baf29cc21c8dec8b9b4f3c10f447988f23ee22dfca1f086a28a22dac057008201ca2d9c3e7044516c65668c6281f3088407c4595849e096c7d14585800659122c1c2c31b5d07762ca81dc8ad74d541cd455b83520b522aacab708cf29f407a8a92870f267456d8b1e86ef0fd423341e3836a229c30589d306ed003e06290611e7e00ec1f2906d070e15543f7877903c6011400741e3870e00ec062906f03c63a8c20481208aab0d4c2c0906c8aa7015ca99800325a5152656f81ca8a8b1d4497545418e5a231a29bc02306720032296cd3f0401149625786628a1b56f486b44fd8c36031c5c3415789fa055c0a98f9a89fb3dec0aa917a899f06a40b2438388de355c057847b23b901ae001807280970e0c025806a89670ce493f809488eb0ce493f81d287b359ec1c983d883cb1b8c2c185b90bb6212490b87bb0c560792192c31f28663a32190cd1f0f01025604a832500d204f45e9409586ce0c940d58069019e025477b841f0965025623a85e30356033c0599325012a0c940138217064213f42598e1b2d520a140df88df19fd12d603484da88eb01a41928106812b0c9401381ab06421bac6c0809508ea032c18b94970a8a01e477781811a5212d223ac1ab019e227ca858c291bee32b204ac6eb064a0cec10b8069064213f423a8eef2a1a032c0598df7012a107c27d96a9099d0c9619d8003064a118c27e8475093354341cd43258006019c0d59325008a009c19d821700d20c8423184fd0a1a0b441928ef7254e149429084988a4b344454881131f4d0c960018069064a0e7c35588a32c462c22286c4fd000606ac19d821706421434290c3fb0735143616b8003264a033c0348515073614345d8451580060e7a286c02700d222dc2c589471a4a371227ec4fd096a3bc227ec2cd07f60f141b383fb042e06ac19093251c3637dc2598ed4899f211477b44b5859a085c0d5832109320d9c9928e1b096701a409e80948933000c70093251c361e1224bc02701ba36044598eee891b1b7467f447580a25bf2027c04b009d11ce2bc88a111461c12233cdd50eb6005400b87b488c71c9c03480e2888f19e433743f38a2a0fca0f9c6852c59008601081f28887000c1d0443b80065c1a07dc51b01f5107e02c970a8427016410943ef800646b21f6c0030da9011603480448377009c0dd8e350e9a15aa1f0c55d15ad0f061268b64871b1f5c74e43278352321217ac1b51365098e1318e1e85df16142eb42eb804e150213dc58d1b8108e6013868283e7004c6b841e7830647c20dfc589243d06f600d9200836f15e41da88b4830f10cc2188a3100d23462094cd15131210a43bf40fb834212f413d40f992c607ca074c137030e280a046c3c7011a0f0204ad2b1067249fc26d4093812644cc1bf8ef881270df41c98ef2808b024c00185c50252011404983ed012a008c00186bb110d025604980030b8a1b2498383ed012a069c9f3802304ee03f466f805500f1025604983ed00064c1c0119497062e033413b809509bd024e2e286c901d20f2c02283ed018a024c2c585eb07420dec8d681bd18a21094b4d8e40812703ec2e286c901d201141f681b72a4a2f1c0df8e6b01261bd437d8e17037a0b62049d52507da0e940f3808f282a03a4a9283ed074a079c0498baf008a39ac0df8cb9011e236c07d8bc704020094126851705ea301c64d80f883cf01141f6952501d239ac0df80fb278e137c10b82eb05b106fe022864e81f72d1c10b80fb008a0b5432740fb81f64c1c2e292fb037e5b4c0d582170e8906fe07481b701f617ac7189645043e4c1c2e281b70416081c52482a105b61d2c70686d109be009435f40fb81d201142e295250122162c1bd92fb235a06f462880fb07f2087c103841b2d365a1a0dec1ab019d03ee1bd83ff2e32081cb4d8bd281d303a407d80230b8a000c094c217294903ee2f996d3008a0fb407486bb0006017c0de812902720bbc0a2821f084a09bc60980fa837b000ca4b84de825301141f680e90d764c1c00181b7019a525c18b854504ee221a074c0450c9e171497d80cf03564c9402294c10b160dec048930707da087c10580e92546080408340e9854617cc36888db0e9643e4377867f1e4a439c13290070a0e0f84094404588760114074820b2d12240a022c045037a134a022c0450bd606f4074843b040e085c10583ed0b8a06dc0f381bf04721cb42664239847209bc9e78c328473000c2f595a92cc613320f3c0030bd617140db82d92c8a5c140df8578837b01141f685c5036e06f40f385eb21d1079e0de804501d210ec1038217041602d419383ed0ed6079cb44823886df10c484f423996621d2cadd82390006033418b841f13ee369c177826f0ec508e61cd967c83cf0fb402281bd0b8a295c3a595bb123203a421d82071ca64a8c26f80252b0a304c48141bd81d2011421d820704160c9c61586ab0da24a8c0de82011205) (q (ReplayFast.packedGroup 6 0x289c2848a24850719d437241d58cea0adc0858741098a1e1c3e2886527e60a0c0ea8a028adb1d0426281a1143a15b450e87dd23b115b615b810b0f0e1f14432856d024a286407685ec8dcb38a451244b5896a0ba2336c6310ddd16f63a886a90dce1ac42c480270cae229c196452d843e356c16a44db850a4562138c27111bd123633f86ad0dca128a179c7ab2b8e0ff478e42c58b160d72158c81d2682180a04dc06909b6000c70a809b0562085c26d8003058a548c0208003292e4cbc8d7866c858b136c1588003054605cc1eb84d309965264526848c8137136c15882a32ef2085c001802700d20cdc77b85f3265e04841d3809d01360f5c2a387bf10525acc6d442b189b6000ca4b8317004e069c15882c506c214b461485c323f60bcc93e452d80d20f7c2f942c585621f1c26d800300d20a8c29686811dca0104a6d8afd10ae10d41628b128a5b362c21a85bc8563136c00182b10b7a01a4208c4351b150ac620884db0546000c3e386811dca00fc158852d02d9213623285808a5b0a8c00186811dca004cb54882906cd0ac600186811dca00fc1588e1902420fe4296441189b60a8c3e380270572000c3408ee5008200fc0658bc519c210423e3c4db00061f1c21a8d3689b70a8c95884db034e1f9e3f3899e8fdf166c78947e7842e4c943b1466d8ace05d2333c805099d136e0d388e5019e02c493f82a32ef201a4958841f0aba159c2b48ef70fce04f426d846306b6199c33689610eed1f9e1cd8df702ea536c65647c780d23e7403482c5055a2b7223bc5890e3a1bdc424446b9f4e11dc235477f9c4e494a041c08301391db638a911e8ebf1da41cf4725834e000c4cf45f9800624822eec02f089626da2c0cc5700d24f3cb6144ef9b861d1223dc8710129117e1838c9886a70b4cb7f4297816e000c067428ba40e2872110c45f08b211c47d7417da6a6167411040db884204da04fd13f009e44da04dc34d1c7a00341a6800f0006026c39296ff1285026e006834d001e026c01d8003292e0c5c06580cd018a045401385bb02fa360c13b8353007e0bcc3f780db0ef21efc0ac809e82fb011403485890f562f1c1fe82150b663c72041c34d022a020c0018e3d1959020e04187e5000e0a2a041c00d010601ec1b98197069a0454013888f2e56360c1cc87bf08f605f47da428b810601ec1b9910d2076426ca908409297a3872041c07b052e088c30c811506e600340cb803b0b020d4c3f3875f0fca001c1a6910d09de0a2c2048083205913be05585930b4e1a3c5354297822a01ec1b9800d032e00ec2c083530fca1fc41a693cf221a52f414580ab03ae40d4205944b161640a415982c5057e137c6a48d73081e346a145d4bd052d045600683cb022a0f94145809c87cb0e541b0428b87ca065e04d8f3e822b0f2c00681152de2027604e908e822b003408a83e320dd04561f180c3a17a075c81e409b9e9e075c79c400d832e01ec1ca8065221a008c06182cd05a60a2c19d8339001a026c11193cf29b6297204dd2eb0c4a17742fc876d01362acc6628c7b1442314c3e38858801b424403d8373221a39941e5857524ca4bac31286051b7e501c6578175001a1dfc09b8031090e13bc1a987e5022a001c92b90751e8a054c7d5457584464f3c4ae41978046030c001819688e73d3c686907e818711cc01180c3042e000c0e99497016e4dd4034828b004e213467f8ccb2742237c4be8b3f0ae921360019497062e02dca1080410ac25a24b23802f08aa1ca467a44738186000c0348e148187008c19d807b072a019406193cf24ca088a110c22108e514de1108536830b08840c243bb84420eea425c2211f9d0216110808483d708840f542c784420b1a424c22114b52116110896e873308841cc44e38442138a415c22114a520961108b50901f088442a432184420c82404c221157d20161108e38900708844f047fd84422fe2138c22104e10576110815c8fe7088460247eb84422e42182c22106091fa61108b8c8ac708842b147d5844229c2178c22105e11cbe110872e8fa7088469447d1844234ba3dec22119bd0f0611083c084c7088413147b98442353a13dc22104f51ed61108a988f5f088470f454d844215323d6c221237d07fe11081fe8b9708842e547ab844228523cbc22123051e5611090568f1708848c9478984424732196c22106591e161108ce48f03088477a477f844227da3b9c2211ce11dc61108df48ed708846734769844230aa3b1c2211c351d1611089f28e730884584405b8442016a39ac22116591cae1108bc08e3b088449c434584420d12380c22112190036110800c8ddf088448843fd84420ff2375c221123d1b9e11088a28dcb088443746dd8442211236bc2210f551b56110878a8d7f088438e469384421afa2ffc2210d25171e110951c8b0f08842ff44dd8442161a26cc22109b910be11084d886a30884217421184420d420c8c2210321030e11080230672171c36a80c304221b5a061c22100460ce42e384dd221a030c36bc1910dae0b443e946d78442399403d802306721b5c16b46d580f60e54011833b00ca1b5236bc4c713ed171e03d839500ca4434011833b01c632bc20085c70dab18944ae46c9841e1f42145c0230d920a2c3ae46c980460b4c2698221007e0e54001853700ca060c06d92c9080e25c420a80e28d8f) (ReplayFast.packedGroup 6 0x3e923eac6692a9e3ee2389c71314cd1f1e019857d072627523d3c14f03da278c43b89852e611e6e5db879780fa3e9a3b0d5a12b651cbe06e826527951c4e03f96cb08250a7614e860281cf039caca4709a7ee298a138c24d04e2097237fcf1f08163c6237cca0f2ed6284a0b3c1a702cd1b5e21689e68d0f465c16d4683849a2382340c02700ca1a041fd907d00464094918468187ee0fec2f085e727f2188c31089070af20c647dd87211bb919de390831887e33eec39683f08c1f24bc49844b3800612ca300c7171c4917462e887ab0bde17f637b82108ba317a438e45c9901a102c40087f48ab701f47dc4543849a01f446f403b89763aa201bc03b006e3a9a1efcec91c423aca1b4c32106d22a121b7c13d096907b60a7814b028256dc2bc81ed268501b62bf806c811b0a8c046813902061e6cbbc829d966220720fdc10d2ab5040e04682a302722cc4081977907be08a404d836e8207040c2f585e3011a04e4151802721d1040e29a808d02721d2c15186fe811b0a8cbbc854303f6180c29a9779004e409c04681c3119250548fe816d19e60a7408182690452243cb7a41fb85465de40fd89c108662b822aac621117502369a9808d074907ee15180692ef207ea2a6c6f30df208420e1c013003a070c300454385465de441b44f58c161d3486b8e091351138ea31882a892f13d440744778006193a236c967043d116e37385f488b3230c36e4417891e2bc21f1ce6500f6131ca3243d983ae40fa1eac5eb0bc613ba0d9c60f0c2607e438487a51b8616240d943c388f21d4c53a437f87ae24521b4c0f101ea2b1a190c0f101e62daa144c05300aa1f4a143c70b0c66555a123c1130aa907565908b9e837350a435d41719456075450d404f86fe013a094c369025103e63a581391f850396133863503720ce410b80e505a24d540dc86df0672085c072828505a205c42c48e2a81cb099c31a92c501ca0b5c3cb80f882e3099c24b8217067218d41688289050e4dac07c82d1067205c468f84e282e301a409b81710006168c2394171ab2e0f641238eb1112a3ea42dc83e302e23aca123c56b17a506e613382db04ce18d432e86a90e9606e41238285043e09f405a8691042a1b44b0b85c8848f091c07280250fa90a96422864e844b2c9c4fc41ef9ac6073a082c20903dd040e341829e80a3040c09c86f10dee023410882250dfa05b42c481a7178e014416d8105160d0146028833c82071bc404686ef0205089637e91ef0de2023437783ef0207088c37886f7011a0844377861512b9023604682250dfa040c8f7872901ae105c533422582061bf48f7816d011a18bc39480271c620d148ff93c3044a4a8c42f42258dfa040c8f7808d0e52105c4ae41038dfa47bc0b682250e52069c0b581030bc65a241f7974b19de0ffa081c6fd034e05b49528225283e47f4081808d0e52009c3788139054a127423b8e012d250a9698b80d70dfa13341ea8c8c849f252c1c1821e844b18bc01386fd0ec239dcb26868726ba05b2081c139004e040c2c485e30e5a2c82081c6fd065e129409c83971b51023631780270b12177c39680270bbe17a42c486f10dfa04e4266808d004e1d84b7c810302f63b12046c069011a5dacb2988128273197409c86f1004e08942ef88c30ddd089609c80270de21bf432b865d0cbe1d2c36f8149044a1dac10888490d225de436c867d12123354b2693590cee1d84786832f06420a941278c30865f542c0b6424f924e0d348b58c911d5e116c88590f7049e0b7c62f42a5935631fc6498543054a0cbc236845922b50cbe6a5850b1aa50c8685889ab192645bc8ae91691016440a112c139004e1bf432b865d0cbe09f44608223034e56e474594151992089409d804329ed0ac601388a684fb07e438488ac844b00547014161841657fa09cc6570cba197c3a5802702c21b449ac81390d621a9c42489dd115a20ec1118937034e0c8209cc1612786197c9ac86d1027247fc49b883b1c1904e60b0865702721b44013865d099e49f413e876b115a229c112427d82c204e42679359004e1974b9a886d118505860b0827d0cba195cbbc80271ae90586197827d0cbe195cbbc816124063a2c68f81a70a9a193c00196d50562003a197c27d0e96197c32e86572ef205840b686f3004e1e9c4244163817a087a0b0c16104fa5de43a5926b02c659b48f783c3080e33bc1f7832e8787197c49b874b0f5a105c2314163804e05843a585350de60844460846282c354bc3a5926b004e197432f87210e5219fc46193530d0214d40b0816328b224dc36b81890bfa17441e18f27016e0d1a2a4c43917bd0e7616a81c5129509f63f98027073a087c3e3821f0352197c35886a90e9649ac10886f30d9a05b48f7827d1992516449b872f008615245cf93192a210e7635886a9004e195c32e865f0e9622b410883510de605b48f7952f126e1724389821505aa156c2a9821704323324021839d0b7d1fce47386b10d521d2c93586572aad1f1e39188c12ade118a2dfc5bf086e287a372c05b03a117b640985e914a111e609a84d288df396475b920d200a100a1c1c7f305b102be057846f070611e480d45a9894a1aec6d4456d8b5210b4465428394ae1e2a041c3e5010507563a089df098a068408582b70ada07544198663050628b42f681372b3628922f6c1a92df2))))) (q (q (q (ReplayFast.packedGroup 6 0xf0415182c3057e10dc5f096ff14050f0621b824d0572130c21a83c1194e01a450e43c1aaee0dfe512806919ad0d2e661806914410cceacb855a86031d0c39f8ca6845b03bc0858675045a560c30b42c79a5a4eba0b9c475058e2e2c18b81d3016e0cec0d58cff066605cc1804333801a11d2180cb8b182e0c044a491c107810b1e23a8da900d2168c00690b284732b9c20c415581da141c0aa83328177104c05d80dd1f8d04ae1b38a5081cf12e420a86330c6a16ba004c2c700120e540738003008201cc02a96e111ce41ea073c37f069604ac0048395000601041f3801d003e01540298537164212742508e63104e115407384ed133241f47d3827508e21634904943914c208e49a943e7808201aa1d8c05700d50dfe004839520f50d2e0958b6700120e54020802720f62c840018e65221a14dc73189a52a7e092a095c009072a01041bf8b2b0f4204ac5908bc3000611ac521834b0c6e4f64035437f8012000c3ae80410012000c013837f0b1a4dac0b7807328ea0b5a1bfc009072a000c6858c7111be290c3d0812b129a11ac2eb93d30866151cbb58dc707ea41f2163c009072a000c020807300aa015c2dd82c711f241ea163c5bb2dc24e6483d429d8ce203c44f24295876212e2004c07b00d20a54a14829d00f601041af8295062e009c0b683f50176002214ecfa72b2e09dc5c58da90b4600348ba4295a30a50a40208f8f06be5bd4906856100f2007402a80530f7a01eca0a80e7027611bc4bd967f0996239c307917284a300342dd42039f4e417c128904e8317010c479415d8f3a1edc101406b80d601e20a3c945010b025404285eb14cd021614a8147256a05e404a802702f6088c51785e3149202143a7818b0de237ac0ae872904fa18cc32d82ab2d4a41a20aec74f256a05ec1118a2f0bc6062c37880271bd605e4524815d02ee5de410a8457080a443426f8f2523fe13348348e7306fd062e013818a852b025452842658366134a042c095028e1d3c95a817902f612941118ead010a162435d8134810b12940138a2f0bc6021409a86f104ca115c5904265894a09f45908633093d051e04a8265028e178c533426584ca088a0a3ca670446083c10381b50e9e17ac138857911421374363801d003e0a5419c8703259e051c02d42958e9e088c107827102ba1c0a138c5c70689025604a96d284cb16642cd86dd0e9e358c03a8243042e51841328271245e01dca7b4271826a295c5cd95f100c909963a785990b36090c6b19461042e0834528839b026a0d6c52b92330672467c36a8270828f14bc29a814684871bc42fe411f823e0f9c14e8621052a0e7c132872104850a5608f829507ce0a7431185e100ca0b1c1e5858b07b6009c1b98b350aa6008c72792c9064e221459085a8853b01942c583371dee571c2f78e7f04ca0e7c011833b053a1d72132c7690999090e08f8065058e010c1ed82a3048601f4a128b2b28b2300c969839f094a33240d4826489d3188c31094bf15aa07d2132c60f16fe13a2121c11f00ca0a54163858b048609940d8864902690996032804307b65dac132821f0d0208340d6884a84cb266410c83390ac5090e13283e7023e019414a82c70796162c1ed802706e62dd460182430a0a00b41cf8b210aa6008c19385a98c1e344a282c1b1067608a2121d1ef00ca162c1ed8027048601941ca84a507b60a8c43982d31806183c24cc48f05150f9e08f8065052a0b1c021858b004e0f9c2f086210c465d7c3968457177a099423b8bb50d7e4a74a40890f063235044428861043e4a3c16c447782f206248fe884a87cf019416380430b160f6c013952511565b8409a42c784d61c7214ecb8b16290a5608f950b00c9047e001839b004e000c03487ed06b6162c259804505463bdcae385ef1cfe252c3928bfd073e01f44cc84a50ed21e9c1714097812e04da036c11f00d909260128b4d0491079eb338435191505762f481030dfa05740f383c31d59079e2f485eb0bc6040c01386fb0dfa062e5c1813482bb17a411481038df61bf40818a750dfa1aec0ae85c30206178c2b7855f004e1ea4ab9415d82060304b6986fd02ba17ac0f38795031610b449541e780d220dc3458b290baa0a540f3826e852b348c0c541e7852a0a940f3957282bb0304b69802702ba5b4c06086fd07cd057653b8836820711dcb6980c1004e1bf408185e30bd643a426687d10539040e00180690182040c01386fb0a7251841e2858b00fe5b2c992850502ba0b1a1f3c79505390da603e8fa503270da45ca40c18dea009c37d86fd0182178c2f58b83032604d40c980c107f60f120c9c6fd0df603042f180270bd62e0c40b40c181821bf40c985a920d1030637e81930d761bd423b80c083273cfc37d86fd032656ec26986fd07ce1bd437d81932b7612644008003264a5b7c03f96cb02b9126637e86fb032656ec4058a75000612644e5480b8dea1bf423c4193899a1bd40c983469003030454a46f59002177c2f280270dea1bbc3968aa50999200683485df0bca009c37a86ef0e5a2a94590478b80fa2bc47d244e7a0d23efc1c7912a87cf0dcca168da68327064c37e806912321e9436e867f0e961bd43489461008a0f9c0fc80b5042a16043c594f10026007c3e9884109cd064e37e87a50e961bd434896d303251fd6acb807d1f491fce03e95970c06) (q (ReplayFast.packedGroup 6 0xc2a9942300ca015c0b683b3066204dc2108bd515660b2c15981b518f633140f784e286631b24a11858907fe0e0c2e183310ba10ece3648003221a508c2c483cb079e170ca5e83c701ae17d4198807508d90e0e2a9816d2846000c032826d0c6a015c035803106e606d42c483cb068a0ffc2e1964d0bde164430c8383081210544eb83b3026d105679981368707508c1c184099f4e05547a0438382da0e0c2398136870705b41b9813708423ccc440868f05961d9c15a8ac1081e2c720aac15520f907be0da86f70de207bc27a834f828e08a2118c6f100ae1bdc3b881ef1ac61bf42c4807b00d2085c3988383069d03a620484d3004e102437880510dee1bf42c483e50006019404180e91e82105432d823101ae12e41e7842a8463009c2ef82b104611056013858926d619ac42488ff1a2218d430592048813009c35886a7154a1e221c0c0270b12518c2fa882b28fd0dc6275836d892a1bba1afc9e90dae283204bc09714310c8e3a781ab2dfa0a5e0b982971de1082e10581f50d9a0842162c7612b462fa2110c4d900d505fe0bf906e837b010c42541b9a2661a5489b4167aae65a2468e40e382ce009c0718221154a0f6c0de950b2ed606e20dec0e302ce162c0138221154a518c310882b0379088607181670c46162c11086a90b7a116a110c167004e4cb407182210b161d6c02080172a16188c31082c512c2187c46f8c64858b18842c582c50bea17043af42c5843e14b46e442218b161d6c00b950b0c46188416982750ee60b3c10f8d670442159ca3193011bfd08862c5832306b9038e2c580e306b906e6034825d04ee28cc2148d1a81c708840b3806901c6188c310858b058a0f94a8581b907b636843c2976b0c8e097468d8a330dfe0d260638f868373162c3ad801702ce009c0dc86d10d961bc4341827718c9038e2c580e306b90a5631086ef0b3a2d3a071c16700d2188c310858b0eb6004c1108b0f0dde1b9c2fa86cf0936038a110c58b02ce009c31186210442170c1ed82318f721332110c16700d2038ebb580e2837b593c32741b98c4618842c585df0fee1b1a0b3c0271232059c1d3846280e301c43c44167844601fc20d8a5c81cf543408f40798cba37aa01cce25133226da01bc0371d9a00cc7a1402b8e962424108401b804e3b12000c03123ca3f0420a801b00023914a11839500720d7c1fa87a50826006c01591e51f8210540008e4528461e94b188395025500e60158fc1082a47940008e45072a508c00d803128425bc42ae855f0aca1e9452b81bd0072100cb188079075e04aa03cd4210aca5bc41ca93f902562bbc6b081671b0900e67a680391f6500ae7e0841523ca000459a8e448003129400d91e51f82105401586bb0062000442080030b1a5acc9508437004e48241fb841300f2039c2378221091253aa073c633131901e643e86d92a4a3812000cfc1082a129400d802b0d76163423584370b26009c1b980010d1e11c4073857d0c3618cc2d38491107e001c1b884871bc900ae00d84a51f8210540dc91e480371a3c015823100f2006c1b98e4501cf0004235846f08e210dc244857d0c36164c2ac8370803708c400d8fc1082a47940189429069225ec0954079a3ca00c41b680791f8210548f2801b00fe162c118802b0062000c013829501ce36221b6cfc1082a479400d807f046200ac01889c91f1e000c14acf0914c2088472242319f82105411391e480573f0420a91e50056089e1ca807b023305cc011407782960022015d1e5006200ac81c811900d500ae7e0841523ca2e2c03b82271fc600ac108875300464792015c0770036479401580032d1204aa015d1e51f82105403b82310e321ebc015867b089e305c5c5822724b2006c3478d8506e60a542f98b431f821054018875b0af6414ca158d210b26186c2d3883f000e48542048a66852b0d64727829506da29848cf86710c8203d43268fb8850f5a241b34231a3ca3f0420a8b8b00ee089c5cd867f0e2a1d2c3d7844f005608c49bc80031cc908c63a5890911d9089e3b586a9138e1b3c1438c3a80ef006c7e0841523ca00c4394871b06921634a148633000609f401388b9044e14dc88683391cc2322200dcfc1082a47945c5802700ee08c43028381093a0d2400d89c6870308c4394875100d23f0420a91e5070211d4af886b488eb163431a82b0870310dc2378fc1082a47942358231182e2e2c03b92bf0c3200c4347859308ea3e8c7cf849d069239142c68381129e1d6c4a08221000e0fec41f84710afa169a24ec0692be111d67e0841523ca11ac60b8b8b00ee4afc01c8f3d1e7225440068f4a88e33d4401c8fb684631d44118862488df3ebc01c8f4888d73ed401c8f4e886f3d1401c8faa846347947e08415006201a4af8858b17161d6c2c580270ea224d42f0871d1c9d01de03480270ea215742b486070cfa01dc24895f12ca617a4474407780ee08c220acf4300723ea20c8c015003a24dc254411d97521eb4580811d0321101668e976b10250f06284851d177e109c5d54387870e109c4d642c387820b0c26182e5026e101420a84370342280c23582d11456169401d8a2488d70dccad585be882b130c1b9806902e641a41b7821710e246bc0078a4d284625842684405858610140348437086a320c085951306fd101616184371436042ca898a248587) (ReplayFast.packedGroup 6 0xb0c91b8fa501ba4f2c1cd42c3800a347a09ec10906521c9409e40a38a32335a01ac2c90216028c29586790d3600d4466413d865204f2154c10905520cc4161813d996a0bc409e42c3996a52640b98c6f2ef20b0c6754331855216fa157c50919ad0aa6263810919ae0aa43a58753279a33ac653895d27a20fbc2c2830f030601cc63742a999ae131c33f810912461ad4151813919d6146c07d83551066329c3c3949922ae31bc1548c8283330adc6b64109826e04246758331194e066464182af0a460d520ccc37119d2042467581370662329c73e87db10ba1f643e687df0f2636f466b81992eb61e6a1b8c10919d604dc1988ca72c0e335a198ccd7026e04246758523032a03ec25e80f1106620c43c388150f1e26e464a833118de58fc16182a9119e33a465a8c83087a131c9134331826e03c42078c830c2e0acc5ef4109826e0424637837106621d2c32f837d194e0b4c48086b9098e16fa1becc6f19ae12f456292f305460abc64a956b19050cc6674810918de04dc2628cd701e2245c41988390f0e1f848ec8ca706fa320c16696d3066228a21bec2b70c2d0dc63458c830cfe04dc116cce9056e042c6d6959b19ad042609b824d19ae25dc65381090d1619fca83822c82130424140c2bf17bd042609b8cd712ee329c25e824d00fa03bc3fa810905a2320c08586172b361e0c3cd870d0f860a0432886b11f61042609b8cd70a3a12f40778ce90c96245c59d883302122054241843d094508b607781950d1619fc6418ce91b5a52ec085945d045a2cec321882d1929066609b8ceb0a52329c39e8dbd0332325436289b9111a3a0c37680ed280631ba1aac48f19ae12f455e434fa74e1f2c29242ad994e085463796671b7a0ab40c08abd05920abc67487d719050ab6aaa8c83055a2f7a198c69f17bd0c9e2198da2812f025c6324315872e00c41cd41ef843e07e40348099129607bcb5b8d9d10990c36732910d0082015c01742f38676008a16ec2dd03fa2f541798a0300d239b41d78d5e85e707f45ea843915162f7c1d7976a83fb10cc21881fd14050b7629d82dd140601a41918e6d05e334fcb44429783560a5a16ec2dd0a910b8e1f9870f030d0b7629c853b0bd21d349328a8a857b10f473b429982721dfa144c83705b241a2141c905077d027e7b9809f1df909c625793ef25ba1492132cb751805095e1ff83a12ae5079612b81e484c71a6467c9068848322f486b423d8aaa435a118c07d138a3e9c50e8a19042b0c3409b40798e9601e20fdc4b302e507be37b8270830f12ac0fd4105885a061a01ec5770079022e04581048043007c01041d784d601f4a4580510d621334a3882d70e9e49aca0f93f6836f550c171418f8ad20f820c6c027036d043e1be810e826b26642b14121804e26d208ac40f0719032e03483a6818701047424089adae2222041c0c320dd01ce402927c807b158448340318062032c01181350006009c090821f0c42188c01e803f0aa6443473289750b8a07d403980830bce1fec1f884cc80e704d4090803d0aa600c40658621043e00fc0018e6512ea171488681f512ce188c01180730482283a039c003007e01cc02a8553072a008c0448603106e08cc14c4089807e01cc1448e6500464db450884cd2ad608f4137849505e100f60658135000600c40908023043e259c10a81210062032c09a86230c42000c01383951b060dcc011910d1cca06340eb808301d202742f085e70ff600f423f8355151e1f943dd808903ea13a416e827714ee3a4430f904c811304d401880cb0046075c1ca809d08fe0dcc090862101061fec547811500063994886821f12ce188c01382bd030602241fc8263202e22443698264831b04d40018e650242032c018821f12ce188c31083950046015c141818d0006259c711418d8c46188459f8263031a2c341ff818e831b188c31085ff08aa0dc43d74135831a04860658229008a048402b96a9050d0486114821f0046282c09040cb826a07bc1ca80ca826b04d403d96ff09a604d601880031cca0bcc13b8231026a1c5c3918a5710a2187c1558314826b00c41ca82f3046209dc12e80031cca04d432489230f4a0cf422e87af02f6106431b890b139904d601882f3046209dc0018e65026a0aac3aa86212b56187c18a423184ee000c732910d12c204d43aa82190c420cf49e3817702f208c417e86ef0d261a24997869c8463097413b93b504610c663d287fa862b09cc3fa42f3800600fc039828900a6154c7328999064e0c52132c5010cee1142118cd33077d085612e82771399075e83883d9217d03a67d28fb503ae3e7a018c58901d20bcca11803103df008c065800300c9032e0b9807a806303a401885b303de01ec02280cb04ca08520f7c003069d03a60f780690062508c03d8065010603a42c485f50b861be20f7c027006216242f485e10c4618842e38319121e230c76f41b18c5e19b2018c6c9006206c437b86f104e207bc1fe8230836300c43648589284606c42e185ef00d207bc03d41b187fe0e02018c1b507320fe405f86fd0e3a0f2c283805700d60054a5f80310d92154c2c494230c8612942e9800d04da368431a868f0d5a1a9c1fe81b10d821864034890f00f60f8c2c88373070622047a19045210a421c1988e9e8707423c7da90ad08d2388a198c40b0192234c66841ef8d92))) (q (ReplayFast.packedGroup 6 0x228476281c5073a0e7c16c84a503fe16041e0848f0dd100ae03480ef00e25b4400180451296087c04085e30bd6009c084802b0d0e0b6403781c50af207cca40835b2dbe110a040c0ef024a03e402280710212043408980691232009c001812f012217c404085c30266542c12b41339c1e01ba097c0ef01f201140388109021a044c707806f01de0114038810901f204340898e0f0006542cb6f412581de03e40228071021204340898e0f013201a437d824e82270a8c16d874b1f0a439c252807d0a0e2e5c56484171f4d0436391836481f301a4a30802701de0b5416c810d01f22282086c0ef013201a448c8071000601148738769172e02441d08d670eb501be034806e8213000c0fd88e480df2914037410380065952077c00301de11ec39240ef81de03e6001962281df01a40fd8003264a03e4077907d198e053a07cc53b00d217cc2b980030736035e034858b00fe0fec06b40ef80d217cc2b980030a0e4fe41cd858b00fe035e99289468153044c233407180060e7c05480270de21bdc2c486b101ae01c42f1834501ba18cc6a282d680e301a403840d78d6202a401386fd0de21bdc2c48003008a01a407787311232035c3d48095049d03be358802701ca1bc437b85890bc6037416b96451cad037604c8457099902a62c48069004e02a477b83370f021992054c0690bb1028e5909068811b0e94081897e807703749e54035811a02a4661803519ae149c0a4803b19ba2af408682ad01462f7c0778c6f057e22743fa878305a21f0c10b8c830c5a3162077c0a30152330c01a8cd70a4e052415683530119028e0548346811b02a4661803519ae149c55e80f1032a00ec66e810d19d20f346538dad0a4a566cafe883105460adc637878f1906103c64a812f1372056c67596d3145100d655e803b19ba04dc01a8ce90146329ca4c8c6f01de33ac04681390a665de467182d11906335c258810d113a493c28940ef826e00d467480a3194e52646378abd050204f455e8137006a33a40518ca7293231bc66b80f30076545466e40a3a01a02a466180a306a900d609b803b19ba19cc55e810d03421d040778ceb006a320c07c8ca70e9e15c463795af19ad03e60778ceb011a02a46618abd007633748ec83550fba142c40d8ce3057a295201ac03b19ba2af425b80f9194e07c48e291d90fba1e1c3e28865006903e60778ceb011a1d0455e81a10152330c01d8cdd021a2374671850b167609c41a780ed0c8608ac12c827518dd03be3a08abd034200ec66e84b70152330c08696090a3e20cc432858318de03bc64182b7069e2cec270827081df2af40548cc32c1220e43f091d9194e00ec66e84b70e8220cc432858318de20bc410851f034204342078571192a1c6c18d80ef19c610749988133199a0e8c249876481df00ec66e8abd096e1d040548cc32c1220cc432858318de20e43f091d9194e15c438b82cd1036295421e868f1c4a52ac7fc810920d102a655e803b19ba068425880a90ce61d040778ceb19ae03ec1e686450bf657f47148833194e320c63782a31036103c52a8187192a10f4671895f026e2144298860081df335c07780a90e821a3c55e81a1007633740868027079a57f42668ca718de1d3c07c88dd0d9e04dc11687030e0a566c5b48c830cb60d1471882a304d20a6a07ccabd015200ec66e83cd194e1a3c26680ef0962338c6b5843f0a1232548e78f0d1bd103be01d8cdd015219cc55e84b10342141c297866319ae338c419881b030d02a601d8cdd157a12c40868ce901f21d4c13c8137055e33ac0548c9501de141c2978cd719c604c427292db106620bc40d882105c503be3688137157a00ec66e87030cbe195c66b93ad00fa238c2278db919c502a61578ceb19d209e409b80f90ea600ec66e8abd0962043409780a901de31bc32f82c319ae1394671852f2d1503be6748279026e00ec66e8abd0962068408680ef05521e1c1408124855333a413c81370f22130466b40a999d209e409b8abd015231bc1c28cd6815333a413c8137025e0c6c1578ceb01f21d4c01d8cdd157a12c40d0810d12025a7c32f8a2902ee0b0c2a79225106620bc054881b1042333473d82a919c50b0e283850f0e061b3c67142af99d209e409b80f90076337455e84b107961cec4c58523105e20c43e6878f10ba0abc097845f06161b14741895f088a0bb428892210c56194c427923e855f00ec66e8abd0962262c41987870ea6043464a82af18de0b4c20796fd190628a45ef82b300c64fca157c03b19ba2af4258828105c909e607c949918de2af413c8ceb05020aba13cc27901f25264637875300763374046853502725de446e896905a2338c64a9261190509e607c949918de1d4c01d8cdd157a12c40d096fb2dce0a8c64182c319d614d409c89692da2325437596132eae1f24076827885870a8c157c03b19ba2af4086951319ad03e66538abd01f2400c1aa40f985860abc67180f9027a33aa161c137055a147466b42ad994e00ec66e8abd09623d5c156835485530b8c66b403b80762af209ec51b19ad00ee01d857482130b2c5ef403b855233a40d08109027a329c16181732ef233ac5ef85a3059600ec66b42c38592320c09e8ca7055233a408483ef19ae0b0c2fd977919d50b2608480030236335c09e8ca707de060c3338c6f01e60aa46748bdf0596) (q (ReplayFast.packedGroup 6 0x1334a3f832a82271b3c94540e78026193a057cb6f0a122dc2032c16f0485007e16980b8802702bc0328013026604f408981330026047c057801f141e019410f812501ce0f6c68f9690824b188c19c860900a23f0c40141138266004c08f80af00ca162c013814102a64c240898041043e0ce4311862102ca1cd4a5684fb0bbe04bc3dc812503a9044e0a0811282a7050400980af065e0192089c113015d05060998013015e019409ec3fb0bd2039c0b64133823e007c1114013823e007c11180af00ca004c2f480e7026e0f741fd8f4d20fa054c7d94013803e02bc032811f0b16088c31080130062594a009c0af00260e7c092c0af00ca007c38980af00ca162c0138623052a118c39086ab099a032c22b4013803e02bc032811f0b16009c27d950b0eb6004c00b81cf0396159c2b4946128c606fcb5b86dd0376049436789ab012e3d3208fc11f279e118a08fc133028204f40578065003e0a8c1fb83fb0bd2106c08f816d073e12941ee8498828304f40114133826604f600f80af00ca086403f8cf6815f02bc0a0813d003e0ba454683af07f217a400f807b0c46061c2e6821900b205aa0c3c01f00f617342f380270bc2182470b83af07f217a410c8d9102d60a1420c818f083d05ae3079024828304f4bb5801f05d104f600f85be8267007c11440af803e3474311801f015e518c9968d1d2ae604cc09e814100f6132c1bd8d088283007c68e957302664cb4057947b28c604f4013814102d65934b14807b1dc505ae00f807b06f630a46564141803e3474ab9932d015e15b4304838129520eec202849721a6118209ec609083e1062057c01f1a3a55cc30480270bbe179405784a5065a36a2057c01f1a3a55cc3048133015e3bac09e814103d6132c5cf4141893602fa09ec5e50bbe1d3401386cf0dde385c22b858711860a245cf88dd067208643bd40af803e3474ab986090e9a17942ef8133004e004c05786cf0dde115c36388c3099201ec5cf40af802a551c202401f803e02bc0348045005605cc09e894b043e0e742cd87951ded007e0578069005604f400f86dd0be620a41fd8e3d0969007e0348045005605cc09e894b0f4602bc10f80b500461c643908b0f051a093c3b5801f05aa19ec99282fd04961f4c13a40af80d201140158173027a252c0c382d9043e05ac05781c5028237e40f384d320f505061428027008a01a49fa82f705f23bb46f381410be6162c1734187815e05ac0348045005605cc09e894b00460b3c0c381a121ce1da477b879f03460d040a741a3a0f60e44256892d0a4641f20d0c069027a061c022802b02e6252c05782cf02d601a410f81f9004e00ac2c081a10ad23bdca3087010da2068c6b38f8e8347087c0fc8581008a07bc94e846083431c5c390802703a21cac4cc858b04ea1b6c23241878f561daa057c069008a00ac0b9813d12960b5414680af048621a2057c069005601140b9821f027a252c16a828503f2061c46f81a1015e01fc10089888343061c015817300d2011409e894b05aa0a140b58d031f4e237c10f839d05b607e401380230ed2170439c858b1dfe2b1c1908580830f01f40b5c02b02b705cc10f80b5004646b209ec02b02e634fc0e940af815e1602099c35f00d227aa096c6df0fa9021618985f680f308a411180790b86106c0424079804e08a4111807907861aea03cc6f100f1037609c802701ba5de419c85bf0a1a17a431085df0bda04b40b591ef0c7d037611480dd004e55cc3048133053217942ef91ef2d9a1d12099d5730c12009c097d0d7025b17942ef8458825701f44e28fa4824b237c311862109ba527202cc1cb00b208e2091c83b0c49044ea238064821b0b1c19940f981f202e412340f9817203e2084c07d048e03e67d380d791e22f2a05cc03501f256ac10c96e703521d440c880b91d82035a05cc0b901af2a445e58bd9179e035c5f181fd0a6a2f5207cd5ab05460864b7381a900d205ac0b6812d01da2f245018bcd15222f6418f80a7034612f4077c10b273d03762f481392de902e605c9615088e39d206bc64d0d8a0c247c840cb8abe15bc2e184b8813f161c26584d3091a295a04ac0691bee0dcc08c812b1bee5a2438d93cf019a13ca048c6a125ba220a027c3d3009d019601580648103098c35d8be080e318a4122402b8006588c001839b00d202042f785c3000600ac04a8f1d0ae63bdc03883fb06b6035c00193250c9e13346998091196e4ac49fc81a70dc90246001864f099a34cc992858507960dcc04887110556027a04ac0030056193c2528069010215cc19b8071078a0fec06b80cb2dfe1c949fc8cb724622d5a048c0732d750206040802701221d2c03885e30bd600ac034890921d213bc3d58733043d024601596fe810302440018081035649fc04a4091820601c2040c02b0006193c2668027010203740488027099a01c401580032dbe03bc1ad9237290209d456940dd81ba009c01584cd246e0244077c07100065b7c06b967481bb0204252802b00e2000c02280dd2dbe18eca1b835b2902094c13a8b4881bb1334013809180e2178c2f585851769020601580710bc617ac01380690f561bdc06e87f280e3048c1e2406f8356085c182402b83f6000c040852101de01c4b688109010217ac013800305460114034899f264a087c4a5817b254e07e401586cf0d96) (ReplayFast.packedGroup 6 0x264c1c586b680e30094038802500d2004c02783ff0c420ba420c818902d25e2406f809e80e301a41fc976b05d1013e01285e907b65dac021c06905d10096ab9804328c6182420c817b03064f3c080830500260092021d5730c1201a4202849b004e032c2f2874d0d9e07dc108403d8c1210640bd93cf002613ca012c03102bd006618a80130bc2009c01289d1072a1a3c2f483db06e60f2c30c801914de00f47a08551108e201c76580c713b100f67bc916d1e0a013c8b3401980d2009c2f085e7004a230c00989d10ea20c640e786ef0bd20f6cbb58395094a21f41fd803d02da00642298043067a05dc27f93f9196e2b2a021c1a5029e08cc051403d80d2009c2f085e7004a230c00989d10ea20c6431085c7228a073c5ce86ef0bd20f6cbb5839506b60fec23b818b0f62048c711803d196e061c10f89bd02b202f4090851b04c100f601385e10bce009446180130ea20c6431085c7228a062c1fd835b08ee1ec409181cf173a1bbc2f483db007a081c05e8121246100f601280130bc2009c2f388c30632062c1fd835b08ee1ec43a886210b8e4514091821e804b17a407b804307f617a41ed85e10bce009c009803d004a4c2c00480710176053c99391fd04ca1b4c9e240bb80d256ac964407187b64c2c0098da104ba006409f923d02d5010e1ca8025804a00f6021803d00120e542f480f70c4618841fd85e10bce009c009807124621af499480bb2ee62c841444071807a0e541fd801300e2030e43c85470f7d01c603485b4808717a407b835b002656acb5d810c807b188c31080250bc2179c01e83fb004e02ec439403d802617a401283fb27f232dc9188013196e369456840258c420fec2f483db0c4600f448780f726160d6c2f085e7004e004c327802500864c9c09d8c0310e6112c8f789a30d8600bc0d48162804b21840fa8fbb004a4acc0a14043a616009c009804300e227fc17a96bb17b902ee0b691fd176a1afc94e40a38d82190c2e986db23fe375c27f816d27f2234c24540658146019468e85ed07ee4b62051c065031e1c4a032c58b2b8e1134209895c80a3133405140438086004c137404380ca16b40718027008601442c58013020a00541fb80bb233e178418c893701850416032858b2612038c0288cf107ee019400986bb0b5a543402885e918e201f43e08c0320d224fc8ed40e380ca00ac72c40658032004c07181cb00ca09cc028820481c7074400c80650bd200543ba4019802601941398051037e01a408283db00320e54bb5812903720c9c07141b98b16009c1ca8069139a004c35d8c710bc20b0418689968253004c35d8c7120d206e4555840b146a10cc2a380e307f636aa00cc1bf0026019413980510c9e01a41ed976b002a004c18c83fb003232dc0c38129018e3b740ea84291a550756aa78636825328f428d8a368033281400c871106922fb2082c1bf00260194139805100d204a408283f72ed5074e03480131d590416009806504e6014408280e2837f1134009806504e601442c58573066e07440df87a9131106fe0e8801300ca09cc0df41d1802601941398051005633c20c2c02b044501960e8818500ca00ac4a241d1830a01940158051002609b48cf4065804e162c009862100ca09b438e4065802609b42ef8064830b0614009826d0c42188c2e394930397004c2f483610202193a0c2c01304da06140dfc05114750616028858b00261f3c13681bf030a21a412184d3118226220dfc58b06c6591499280130549014600981d1039609340df886900a201f20e8c2030b2a3e9412a904c8397009c12680130c42188c0df85c703962a94a4941cb8c4618840e541cf80262a9438e8aa68397093413d41bf802647aa02cd3cf00b106ee020822083632ca4268906883474e64b7088f883431d1c1808ca882035b5400a40d98202520406c84cc831f17a40158013028e189a091d5ab04322fea07bc58b0cca06c478e40c386561332060c057073d025e142833906762f5a036c7550245013602083b08097372c90640198b16508400a801900260f7c75383f71da23b740438ed907f63b5c759847d07ee3b441e580131d7615fc76486971d9e164c02594450b55012e2c9840b009a0cfa00ccea7002a0fec1fb83cb0b16004cb4283731d923b647678ed11dba3b5c34b857f0b26021c20585ab107e001c3f8836b0752121c26a84d729c23b4a00ad50b07ca012c036942d10820064753801501c6025c1e9877d1e3501b602583e501c601b41f48ea680db162c3ad804b0032030a025c3e52a16038c00980c100da03dc1f490b92176254c02540f78026542c1f280e3018203dc036d1e5030e3d3c7a28f2d1ea6273c03640f781c64cb4060858b0eb60054a8583d3012e429400c80f6812f00ac009837707b6551c4338e7704ba025a060c0131e7e0fa41e9906b20ca03041ed40198b161d6c00b8019031e0684a3d946325662d3c1b641a1831e162c3ad8019002e1d342ef862110121ebc3678456831f4cb4015858b0eb6005c48c92b3098e11e207bd0a7214203dc7d6404b9e9a00cc84c857f0d2e031c025418795f63cfa0b7d1bb22ca2a7c15d8c1a807f00fc4cc806a82d7489c1df41658fd202dc3f541538ff22f2a0a0c56f0c6218d490240db82da036a09ecacf170104ce00e801500d504be7908ebc824b16bc762411fa872)))) (q (q (ReplayFast.packedGroup 6 0x1d3400a926500de1d3400a926500d2246c00a809f21ae59b43a6926501ee0864151864300d218640398a1906fe285c07984bf1446141c231853513b61d042a7809118f220bc0ec827e80e7005486b966d0a0e1d3493280f7033a118caa185352b2e4c4c34f406f80d22b2a035c7770fe9018615587f4808b005486b400f804a003c00192b1006701a400180331cd900960128013001e000cb22932500e6011403084a500d63ac43c6969b07d63b1c16c806f1566086c32f8e6a80df3b1c085806b043e07e403480350026000c758861d026e0a8cacd858080d7129403480351cda4e6421a843b17a5018609b8069006a004c151800300d63ac414b8a9105ba2f44085815700c101ae09b8069006a0a8c001861b0c3a41fc0378195012a06ac14b80cf0f1a02945a5814d00d5025600982a305b202543c68f9705ba1a349184095826e06545a581592b9a185a037c003152233043c6927f02b206ac2478aae80d70c740774045804a01a401a8003011a00ce93f81ab05e1009600780032c8a4c940398069059a0b3c08a802502c24a8c01982011cd9009603482cd059e0a8c4a58099029e06da010c01320fe186c840400f80064c940108025012a0114007964500e6009c1cd839f015a01ac266806f2d12469c319967e812b06ac10b876280df01a41c38035026e023466096c30342574a035c0032c8a4c940398021008a0e7c252802b004a01a4b7f8b1b00b201ac551813700de29bc54e406f8622292a035c1372d862b145254045804a01a402c836e804b008400780032c8a01a40138cf3234e0dbc0158021001e000cb22932500e60e6c1cf802504660a4c02296ff1636053c0324045800659149928073015a00940138cf3234e475c11a8003264a009c5d993c12da602642a686cf0386036c281806b076e0d6c017402180064c9401081ab042e0b343b14021800659149928073137a04dc03480350546003c10f820f279e0dbc6608021038a0b6404696e10216239cb6180f100c2292a010ccc100d2000cb22932500e60dbc01a8027073e5b0c01082d9050a0bfc64f4021826e03c425280130546009c1678c272dc21acc3b483dd19020bac46880610dd1003e0348021019a0344010855d00065914992807300d2031408c80450b1202540378123001e1e94b4480ba8247261c82f835703cd046601080030232198458341198b1e03460019645264a01cc2c680ad004201a4066c173043e4f3c1b740218aba000c1e28359083e033c23181ab279e34fc010866e80934fe429d90248067000c992964505b20454009807300d23ac43c6969b07d6216c20180330c360a3c29794bb173e475c41e403380061e3476c80330026000c75883eb05b23ba481d8343010e16dc92581af00921dbc3bc87f10eb2214c1d680d1250613545d3826b04ce5cec7da9569164220f406940bb99f625e2056c9fb04ed02362138c7c80d701a409e80ac8097000c16b82d50d620e7c0b94025a46e4d04266400f811a46f2001c0030232012c71e82870096000c5b180252d661e9436484cb149a0d9c306861111fa0a9c007404b804a000c18b80cd0376012c0c080411f1e50a41b193790d761584201821d2f11012e0c0804128521aecbc484ed009500961b38025042e46bc05d8a4d056a000c03540bb804a0d9c00181b11652134405d8003042e46bc1eb8bd2817701a421a8034804b009403480bb046e104427340bb8006261c035d627000636a2012c04100d6015405d8367050e009415a40bb808201ac02a8003050e1ca426980ba820304e403e40e7804e019c5bb91ac80cb0024032810101ce4202080d07f1e82002476583eb0c3630dc08080330afa13f483b83f50695040645f80659e8204040919081002a0fec2c58065081200acb4241238202048c7d3815d20ee0fd40aa415da0fe0024765861b072630dc0ae4123a0fe0024765861b072630dc080812307ea41dc0aecee120e9048e83a81010ba6100c83e907f00123b2c3e3902f0c3615f461b83cb00662904537897303ae410c3709082820300240918015020200ac03241239d9630dc83f908107d6186c1a540578246015c0a1815d2b56180a0aec1230f6641a20a1c015113504fe38d80a282531d440514123894a015c00a8069024658e4b188e231276122cad581a5051604a41878dfc82531cf419a87df106a5572091d5ab0242005471381230a6a1032091c0690b9a015c30181a50209048600a846301c72a042e6405781be56ac07180f72b5601a40d280df00ae133452688370b9a0416145891b1c46122ca4387df106a207a07bc0150479037e00a8b2480af56ac06f805701c71d9c60640df80d2009c18695ab221a087c10689bd0d920054592841908c6101c20081751ff21d5a02bc0570ea22092065c0151e4d02ae04e80ab06f2164c44040bd802a58c205dc4a1165241a2051c069002a3a5a04fc0150a1901c63a88f06809f00542a24043863e0572012c6152bad006603e81930b623e9a00ac043009e00542c48621004a00641c0835c8087013c00a80250032188c3108589004e004c2ef8aa50de2115c266835c802b005402180250032013c59a835c809f0c540124015804a00641cf80150735010e012858b062900f649b8654804b074c0278025094a01c404f8755007a010a04fc5e91c7a087c9e78069044a) (q (ReplayFast.packedGroup 6 0x543124167802a43620b2c0e51b3d058e15b863c828f1d2c351408d811a063205aca8b007502ce05a80b281cb058c00a80e506dd01e600a801300f100c601880e581ca00540c240e5802a00d49e780e48207051c38e40318026193c00980310205051e00a8013028e019a0b1c01502790586051806681b73e9cb4d8246803b398c224801d01b5057659e80cf86ea033a0adc159002a21f4071839b072e1b2425286250eaa05540ab80f302961104b03813682b3015c1cd40e3802a038a093c0bf12ae281a092d66d024d009e01381248007000c0b84105800604120abc00312350556001848a82a7000c14e403d800600f20a8c0030589053e0018dba823f009c08f412b800604aa03cc00300f1037600180dc829b000c1184039804e00e20a3c003028d052e001828a827b000c4a24135804e07b2093c02702f9048e01385dc8233000c74b4115804e1502085c02718b5040e0018eac81fb000c0d240fb8006384a07cc003142103ce0018e2281df000c09a40eb804e26da073c00304250396001956281b7009c6b240d180062d0a067c00313dd0336013825e818b000c57040bf800621d205bc0031cc902d60018a3e8167000c4fe40b180060ba2052c0031389027e01388fc8137009c248409380062572046c02711a1022e01388c280ff009c730406b80061d72034c02706a1019e001822880b3000c111404b800606b2017c027005d00ee0018a028067000c504402b80062892012c003145900860018a188033000c4ef401180062872007c0031455001650d8003800600ec0104003804200ac0018025264a003c00882db020619a493e8d81000a2cac266828280230094010800310e2069c1f6802b002600440ba84010b960062008c025006600840158515098e00441688724802300ac010800f000646b405a9325034e004c15182d50ec60a5c6bc96f524fa141c076872f13ea0042019c003004246b405a8871005601a409c86b10d5e00641ac80330bb5009601081a7000649fc5f5402180960094010800f00b2052c0324059801e00ac2c6800300d206ac10b833b24fe176a025c02500420064015800f2915009601580250095006600180188097012c010810c8097012c032806a8097008400193250096052c01581ab042e0b443b1404b800600ac01080690096035c0a581ab042e0b4493f80cf0f1a029401a813719820234213814d02a2042c1928c5480971a3c001802b00263b2c02c907f00ce186c743804b052e3c2a025d181219e15fc0ee401987420dec00c4021805601fc007802101161ac4025915700fa565c5648fa6811700ac00995bd2d1201a403f800f011600ac009802114d21b2c3a588d50126026c0138003264a59141b7846319824c449d6807d089e3e9c2fc80eb09f2340a010c00f0126026c03f808b00064c94015801300d20b6c0d5821702e60c8c93f83050ad215ac03e80350862330497c8021275a16841998fb71f9207947e9409b8056004c07282850ffa0b5a049c07f001e022c001802b00d2024c0d58217067649fc04d80e502ca0b4401a92f92d860ccc325819a8137000c007807f0116024c0d5927f064601a401a843119824eb403e8fa7000647940158013018a2254758878d185e186c16f8fd2812700ac0098069043e0b6c4a580b50b2e1c8c309871e8117000cb22802b00d2022c0b080cf0356087c21282d50d0e1c8438b86cb05420924105407f80064c9401580130da201fc69e8a6911b501fe001932500560394792406b800638f41cd801980d2006401a406780d22c8c3cb405980062e8200cc02b02e60a8c0348019160a35bc0cf87472cb61f7c41a842700d200ec5c9805911ea4b6cb4b4059aae601a444b8059024e00ec01581731ade2c140338d9b1c6e365a033cb9300560a8c29787011b2e01f43a48ac480b301a458280fb2d2d00ee0ad802a803300ac012800310e200ac0b980188067000c07380fd00cd00ae01980030c9e00ac0d3807f0076033c5268189201100ee03f802b0136069c001806900d6060c0c480b7016a02cc05883052972024c2ae85670f62267cbbc86671dee00d42318059086205d41ad803b05c2027a035c06b005501fe01581a700061f9c066406b834e000c0674059800621c425a402b80d200ac066803500d6016466082b3011901ae035802b000601fc10b82b91c1e18e4579814e80ff2604035c0cd036a00ac001864f0ece0ad4b6980030356134c1cd84cd07ba34cc9fb8cb70896392c29f402b80064ac4068802b00d201ac03f80bf06dd01ae068802b00060e241b4806b01a206d401580690fde5bfc10f80db03660f540b340db81a2000c1c4802b18a229ba068c17f00d200d2066c003256101ae007806a81771294056c48f0f15027e001809f015a3bec8a890f30b9244d2056c0c50c363dbc89983b91321027e89d861b227902664218c3c812b2adc5568ab9157610fc9738811090101ee001807a812303d4352406f8c3201bc00f807d01f101ce00a8e2680c3027c037977900d2018432780730cbe24ec35389dd00fa153406d81372b2e3a947d381531a220c1c15f8aac80e7027c0138015048201bcbbc806a80c301bc95a817904325de401380151e4e435c21786071176370caeb806080df027c013801500de1ac43b6406f8e9a0054932806900de277c2148ab480df) (ReplayFast.packedGroup 6 0x64090804d002a100c1ac835b0196000c025801b05b6007c41e896b1cf230848eb92a30119007e026812106b60064001804b148a006e9fb811b02420054201807301960a7c69993a509ee016c09140198006038c00c82d9000e3e9403384a502ba061c65b9071018e11f40594019869a017c16c801080270434001c12101c6004c001860b0432206401280fd0209000e10f80032b55004e00980730006015c30c8751009e037c8ac92b1004d004e0018121009a014c1ac8013009e02f418c809b08ea274a009c0730006015c327800302420134029835906b6133452693f71a6614c406693a508960724017400382420134029835b01c6006c0d482190006007c16696e7007a3324298801301e6055c016806523ae00a400c402d859a38b4031401f8006013400d875502d2181c10c806100a6038c0e6801f002602d4079815502ae19145d38395216d007e00d82190eaa05a430381cd00060184065805301c6005430c802d003e089c0ba8eb1174e1b8c0aa400382420134029835900361d540b482b10c0a08640d4806106b600540a480e30c3211d431981412bfe000c334948b007a0644664811500020fd44738949038e42d4851967901c1000e00d804d01c6048403080530eaa05a410c835905620504aff81550c6611d4321860701960d6c1a6814907960934166949904d60734001954302ae133c6ae8d1f240605b439b813b008e141c1fa805d00be0e54a7181c71c8a428c7d8809501920d0c04380d3033224a4050401b8242013402983590046006c02180f700d223ec16c870900cd010e026802328e20e7a00dc073003604fc021401b825204840b5812101fa01340298359069a038c0a5815701e60554558801a80d3196404d4067873e0132031ca43077d014e026839b00a6048400a84070a6204cc179816680ab0e6c026405382b2013607180b0805729bc26d969a800b00140154045802a18643c68eb1112a05c40108eb280870b6c3a8917f05b501060258220807716e417796a0806b005405a977b02a900c6032839a8053192c328905c804f02e40514025818a10a404c402187d60ef4942401b8c8a12ec28d848f090a0a8c0768da0803337ec01040178296550c7ab4013aa865d7c4734011a0c2001e7648013000e1a3c83483e700aa014c0058b21104e152a005c0cb002d001e0088ec9000e419400580cb29a641a400bc041026601fc590400b827a013439383f5018639b2003d06901ca16dc1e8817f20da15f41c783a30052418c2c9810f0b4e1ffc41f83ab000e002c3f140119d920044009c39500f5004676480e520d2004402683e7010601540d1401181ca299404194290101003e01183a0800b0064008800f097e03c40a4803b00260b3407d800500c200d42d08162802700ec00c8011001e03c4151814900fa0084096802500c200d42d081de802300640a482d300fa00840428025002205cc00980110e960b4c08c401180221d2c00b80e511aa29a4383897f2b7a295c366931102c225840308339003605ac08e84130125006e00b801101ca006c534816112c21ff4030931118761b2c03e83030a860d641ad80271761006e00b801101ca29a452b897f173600341cd4017802201e400d89610ffa037400b85430409006e0338017802201e428640118062006c3278017008a004432f80310036040cb8191572862010c0a781390e961aa4b36870500ea4c44034895900c602a45f88b330a1e406a034c949014e02440454063987625647d88f21014a018c5544017808a004432f81030226195c0349339002e1154008801b008600c40a7865f027203440a8812f1d4a02ba068c0450022197c00d81032e06455ca18804312921c2c0e04069808a004432f801b02065c0c8ab94310086195c03486a901a22524aab81c081a305e432f820480d3010c00d8011029e1b6478692b68037011400886570cba1a9c0688243028e05ec00d80430272197c0a781790d622ec453d81531f4a0afc736404582f2019a018c0d1008a00c406883fd284600440a7865f027201a49888c3b00fa4ada034c03101a21a9c1219423002201a4203810680d300c406883fd0d9e197435380690486508c008874b1b2a525c20387ac806300c4008966d0062004432b865d0e9603d4026812481eb04e432f80f500fa1dac03d814f262230ec08b40f58cba195c008865f196200c49a940118cae19740bb8011029e197c09c807d1f4e5d0c03e8fa708720292008c01101a3195c32e827d05620162045c4a7097a2b92008c6f3029e197c09c874b04221dac1fe867f00fa00448348fa512b203d405340118de61d2c108867f11ce022c297865f0272004403e86f300c20ff4068825b1f61029e25384bd150d022e32f813900fa1d2c37982110cfe0ff4045825b11ce3ec2045cf0d0cbe04e40a7807d18da565c473963718d5004600881390cbe0534379874b042219fc1fe876b0d22053c045895920d1022e32f8439008a33f2021c65f0201004609c82150cba1bcc3a58211011619fc348814f0cae197c09c8ac90d0a07842e781e92dc604dc62782910022587463b8ca3194a029c08881310f32010c411859e829f053c0b0c74b02c105e632b865d02ef0ac4022414f80c2053a0bac2512d35023600a808c82e7039458d409b802a026a0b8c5d3140105ae07296f482d3))) (q (ReplayFast.packedGroup 5 0x2c007c10d2b2e0114037400b8002001c3aa821900e6000c04b915912260b34334810c800f048402680010eaa05a43028607043201cc003839b06b235fc00581e322b211d44b683190025002e00380e3256202d2003c001009a1d540b480cb1ee2001c038839501c602d4aa18878800f00040908015080e1d540b48f71000e181400180e3026602dc11f93e30016003c26680df00060b74acb80e8801f013443e93f70569002e1cb804c800f001c008834d024200043aa81691d92181400180e3002a04cc05b823f27c6038c4f880f2800f017c090804d07360d64327835b0196000c003805f0016061c00181088017017c00180c70016003c03e80a5002e076c7da401781c602d2007c121009a0e6c1ac864f06b6032c001800680170484026805f07360d64327835b0196000c095800781be03646d04001809a001c29e80070016000c0908015009a101c0b284010a7613c40008507001e01440ad815f007e3e940cb8b4b0b75003e001814301be02ea000c0030096048403980e307961864151802501be01543478751009e05bc03587b5013a000407480ab2d61002e007801711f2002a00bc121009a001c29e8318801f0134003800f094a0e8447c80230285003e0908015009a001c20385070802000c29d83b5001602f4303809f0846005c0078142802f038c07c80030d6202b459b92f5183210a4019400b824200540038021080d001e090804d06b204a400180070a760fd40058089030250e40658017094a268200bc121009a0d640948003000e14ec1fa800b287208bc00c400b8006001c29d800b27ea04a403280d5002d002e0948003009a0484003853b07ea0d6c005801b2dc608bc0a28041003e04a400380218a0e000c0718025019d007e00180e30096520400f820701ce29147408762803f032c95880ff1dcd006e005801980ca005e09480070a0e000c0718127017e123c574400b894a04a40058066800f087c0038121009a0054201835901c6013ca1c8557009a04841ac8007009e50e4a3f8bb30c160d6c0398019137e005c9d280eb023e030200bc00702420134027947f1dbe005420183590006038c9fc83c9026a005a00cc121009a0054201835b00e6000c071851700720f22003c04d02420d6c039800301c6006400d801f009600940779481037a001c01c820927f2005430c914b1eda45348a790ef0afe008200fc0190036000c025804d02420d6c065800301c60b6428b80ef2cb206f4106810a80370134090835b0006038c027804b01dd006609480e3004a006c266804d00320e7c1a6800300be00445b3807680370064026801b072a38b200dc04d073e) (q (ReplayFast.packedGroup 3 0x48402680010eaa05a43028607043201cc001801500da5c64aff808f0806100417d83592b5208bc29d4005824201340008007002a002c0018373079618640028011006e003c16982cd175a3ac401d8894801f001400080070016000c03e800e800b04840268001000e002c3aa81690c0e000c071800500fa522c06d83a101ae00d4024835b06b22e7c1fa9715003a239a002c001000e01340018137000a002c16982cd04d62eb43c68031018e2d2c75940118002001c10c8121009a0ce4071800306b603bc005875500e6004416982cd04ea2eb4015878d16960112008c001000e0864090804d0672038c001835b01de) (ReplayFast.packedGroup 2 0x193cf0002024a001c059000300043a6806101450006090804d0196000c071801500021d540b486070c0a0014099806d007e04dc003835b06b20e540048d7f00fe055407988e706163ec4acb80f104762ab2003c1210002000c0038005002a04cc3aa81690c0a038c01f823f01e6003408b4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39623 : (runProg 6 (evenMask 217) (s39623,get4 s39623 0) p39623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h99 h104 h106 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z7136,(R u1 Z3 1)⟩,⟨(R Z1151 u24 24),Z4767,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5244 u84 84),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u63 Z2824 63),Z6000,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R (R (R Z7246 u18 18) u82 82) u94 94),(R u1 Z195 1)⟩,⟨Z1364,(R Z4909 u76 76),Z1364,Z1364⟩,⟨Z2157,(R (R Z5346 u22 22) u86 86),Z2157,Z2157⟩,⟨(R u127 Z3051 127),(R Z6584 u99 99),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4200 u84 84),Z7577,(R (R Z507 u76 76) u106 106)⟩,⟨Z1501,(R (R Z5014 u76 76) u106 106),Z1501,Z1501⟩,⟨Z2344,Z5523,Z2344,Z2344⟩,⟨(R Z3225 u94 94),(R (R Z6830 u94 94) u99 99),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4448,(R Z7732 u94 94),(R u79 Z747 79)⟩,⟨Z1826,Z5136,Z1826,Z1826⟩,⟨(R u49 Z2544 49),Z5729,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z6997 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7166,(R u65 Z26 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4790 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5266 u84 84),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u88 Z2889 88),Z6120,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z272 u22 22),Z4020,(R (R Z7266 u18 18) u82 82),(R Z272 u22 22)⟩,⟨Z1393,(R (R Z4934 u76 76) u84 84),Z1393,Z1393⟩,⟨(R Z2240 u99 99),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3095,Z6696,Z3095,Z3095⟩⟩,⟨⟨Z586,(R Z4252 u84 84),(R Z7643 u99 99),Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5036 u76 76) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2363 48),Z5554,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3253 127),Z6869,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4560,Z7759,(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5160,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2665,Z5767,Z2665,Z2665⟩,⟨Z3467,(R (R Z7038 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R (R Z7190 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z1280,Z4838,Z1280,Z1280⟩,⟨Z2086,(R (R Z5296 u84 84) u106 106),Z2086,Z2086⟩,⟨Z2961,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),(R Z4084 u76 76),(R (R Z7292 u18 18) u82 82),(R u79 Z346 79)⟩,⟨Z1409,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1409,Z1409⟩,⟨(R u48 Z2259 48),(R (R Z5385 u22 22) u86 86),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3124,Z6746,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4284 u22 22) u86 86),Z7673,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z941,(R Z4650 u106 106),Z7807,Z941⟩,⟨Z1918,Z5186,Z1918,Z1918⟩,⟨(R u113 Z2731 113),(R Z5796 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3566,Z7058,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z149,Z3854,(R (R Z7228 u18 18) u82 82),Z149⟩,⟨Z1307,(R Z4876 u106 106),Z1307,Z1307⟩,⟨Z2141,(R (R Z5329 u22 22) u86 86),Z2141,Z2141⟩,⟨Z3006,Z6348,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z446 65),Z4136,Z7390,(R u65 Z446 65)⟩,⟨Z1454,(R Z4990 u76 76),Z1454,Z1454⟩,⟨Z2312,(R (R Z5407 u22 22) u86 86),Z2312,Z2312⟩,⟨Z3194,Z6766,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4340,(R (R Z7694 u94 94) u116 116),Z704⟩,⟨Z1761,(R (R Z5087 u22 22) u86 86),Z1761,Z1761⟩,⟨(R u113 Z2527 113),Z5661,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R Z6941 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z1023,(R Z4737 u76 76),Z7848,Z1023⟩,⟨(R u40 Z1935 40),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2782,Z5837,Z2782,Z2782⟩,⟨Z3619,(R Z7115 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3697,Z7146,(R u1 Z7 1)⟩,⟨(R u88 Z1158 88),(R Z4773 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,(R Z5249 u84 84),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6028,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3976 u76 76),(R (R Z7251 u18 18) u82 82),(R u1 Z213 1)⟩,⟨Z1371,(R Z4916 u76 76),Z1371,Z1371⟩,⟨Z2191,(R (R Z5352 u22 22) u86 86),Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z6608,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R Z4208 u84 84),Z7618,Z512⟩,⟨Z1507,(R Z5020 u76 76),Z1507,Z1507⟩,⟨(R u48 Z2349 48),Z5532,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3229 u94 94),(R Z6839 u99 99),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4468,(R (R Z7738 u99 99) u116 116),(R u79 Z751 79)⟩,⟨(R u40 Z1831 40),(R Z5141 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2572 113),(R Z5736 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3437,(R Z7010 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,(R (R Z7173 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z5270 u84 84) u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2920 49),(R Z6136 u99 99),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R (R Z7278 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1397,(R (R (R Z4938 u22 22) u76 76) u86 86),Z1397,Z1397⟩,⟨Z2245,(R (R Z5371 u22 22) u86 86),Z2245,Z2245⟩,⟨Z3101,(R Z6719 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z590,(R (R Z4261 u22 22) u86 86),Z7648,Z590⟩,⟨Z1606,(R Z5045 u76 76),Z1606,Z1606⟩,⟨Z2367,Z5563,Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z6880,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4592,Z7764,(R u79 Z787 79)⟩,⟨Z1893,Z5166,Z1893,Z1893⟩,⟨Z2670,(R Z5772 u106 106),Z2670,Z2670⟩,⟨Z3512,(R (R Z7043 u18 18) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R (R Z7197 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z1286,Z4851,Z1286,Z1286⟩,⟨Z2121,(R Z5312 u84 84),Z2121,Z2121⟩,⟨Z2979,(R (R Z6204 u18 18) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4096 u76 76) u106 106),(R Z7332 u94 94),(R u40 Z368 40)⟩,⟨Z1413,(R Z4970 u76 76),Z1413,Z1413⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3140 63),(R (R Z6752 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R (R Z4292 u22 22) u86 86),(R Z7679 u116 116),Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5074 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z5617,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z963,(R Z4666 u106 106),Z7811,Z963⟩,⟨Z1923,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R Z5801 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R Z7079 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,Z3862,(R (R Z7233 u18 18) u82 82),Z161⟩,⟨Z1324,Z4881,Z1324,Z1324⟩,⟨Z2145,(R (R (R Z5333 u22 22) u86 86) u106 106),Z2145,Z2145⟩,⟨(R Z3014 u106 106),Z6464,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4156,Z7422,(R u65 Z452 65)⟩,⟨Z1465,(R Z5001 u76 76),Z1465,Z1465⟩,⟨Z2326,(R (R Z5415 u22 22) u86 86),Z2326,Z2326⟩,⟨Z3198,(R Z6776 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z720 u94 94),Z4368,(R Z7707 u94 94),(R Z720 u94 94)⟩,⟨Z1783,Z5104,Z1783,Z1783⟩,⟨(R u113 Z2531 113),Z5708,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6974 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1064,(R Z4745 u76 76),Z1064,Z1064⟩,⟨(R u40 Z1939 40),(R Z5225 u84 84),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2793,(R Z5845 u106 106),Z2793,Z2793⟩,⟨Z3635,(R (R Z7119 u94 94) u99 99),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7158,(R u1 Z18 1)⟩,⟨(R u88 Z1165 88),(R (R Z4777 u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z1984 40),(R Z5256 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2849 127),(R Z6064 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3988 u22 22) u86 86),(R (R Z7255 u18 18) u82 82),(R u65 Z238 65)⟩,⟨Z1381,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z1381,Z1381⟩,⟨(R Z2212 u47 47),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3073,Z6628,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R Z4224 u84 84),(R Z7633 u94 94),(R u15 Z531 15)⟩,⟨Z1516,(R Z5024 u76 76),Z1516,Z1516⟩,⟨Z2353,Z5539,Z2353,Z2353⟩,⟨(R u63 Z3238 63),(R Z6845 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4492,Z7744,(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),Z5147,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2594,Z5753,Z2594,Z2594⟩,⟨Z3454,(R Z7015 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R Z7178 u18 18) u82 82),Z35⟩,⟨Z1260,Z4816,Z1260,Z1260⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5278 u84 84) u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2943 113),Z6156,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4056 u76 76) u84 84),(R (R Z7283 u18 18) u82 82),(R u79 Z328 79)⟩,⟨Z1401,(R (R (R Z4942 u22 22) u76 76) u86 86),Z1401,Z1401⟩,⟨(R u48 Z2249 48),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3113,(R Z6729 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4270 u22 22) u86 86),(R Z7655 u99 99),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2383,(R Z5569 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3261 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4604,(R Z7775 u99 99),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1900,Z5171,Z1900,Z1900⟩,⟨Z2700,Z5778,Z2700,Z2700⟩,⟨Z3536,(R (R Z7048 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R (R Z7217 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1291,Z4860,Z1291,Z1291⟩,⟨(R Z2131 u106 106),(R (R Z5317 u22 22) u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2988,(R (R Z6220 u18 18) u82 82),Z2988,Z2988⟩⟩,⟨⟨Z406,(R Z4112 u76 76),Z7354,Z406⟩,⟨Z1427,(R Z4976 u76 76),Z1427,Z1427⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5396 u22 22) u86 86),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z685,(R (R Z4304 u22 22) u86 86),(R Z7685 u116 116),Z685⟩,⟨Z1734,(R (R Z5078 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u49 Z2509 49),Z5630,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z6915 u18 18) u70 70) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z967 u84 84),Z4692,(R Z7834 u116 116),(R Z967 u84 84)⟩,⟨(R u40 Z1927 40),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2750,Z5816,Z2750,Z2750⟩,⟨Z3598,Z7101,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z180,Z3868,(R (R Z7237 u18 18) u82 82),Z180⟩,⟨(R Z1337 u94 94),(R Z4886 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2149,(R (R Z5338 u22 22) u86 86),Z2149,Z2149⟩,⟨Z3018,(R Z6536 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4172,(R Z7431 u116 116),Z472⟩,⟨Z1491,(R (R Z5005 u76 76) u106 106),Z1491,Z1491⟩,⟨Z2330,(R Z5436 u106 106),Z2330,Z2330⟩,⟨Z3208,Z6819,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4404,(R Z7722 u94 94),(R u15 Z727 15)⟩,⟨Z1789,Z5110,Z1789,Z1789⟩,⟨(R u113 Z2535 113),Z5715,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3373,(R Z6980 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z4752 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1943,(R Z5230 u84 84),Z1943,Z1943⟩,⟨(R Z2802 u86 86),Z5860,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3642,(R (R Z7125 u94 94) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7162,(R u65 Z22 65)⟩,⟨(R u88 Z1217 88),(R (R Z4785 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5260 u84 84),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2859,(R Z6088 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z268 u22 22),Z4004,(R (R (R Z7261 u18 18) u82 82) u99 99),(R Z268 u22 22)⟩,⟨Z1388,(R (R Z4927 u76 76) u84 84),Z1388,Z1388⟩,⟨Z2225,(R (R Z5362 u22 22) u86 86),Z2225,Z2225⟩,⟨Z3087,Z6672,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),(R Z4236 u84 84),(R Z7639 u94 94),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5029 u76 76) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2359 48),Z5548,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3249 127),(R Z6855 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4524,Z7755,(R u15 Z761 15)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5154,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2633 113),Z5762,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7029 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7184 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z1267,Z4820,Z1267,Z1267⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5287 u84 84),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2953 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4068 u76 76),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u79 Z340 79)⟩,⟨Z1405,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1405,Z1405⟩,⟨(R u48 Z2253 48),(R (R Z5381 u22 22) u86 86),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3120,Z6738,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4276 u22 22) u86 86),Z7662,(R u79 Z647 79)⟩,⟨(R u88 Z1649 88),(R Z5062 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2396 u106 106) u112 112),Z5599,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4628,(R Z7793 u99 99),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1907,(R Z5176 u106 106),Z1907,Z1907⟩,⟨(R u49 Z2707 49),Z5790,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R (R Z7052 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R (R (R Z7224 u18 18) u82 82) u116 116),(R u65 Z126 65)⟩,⟨Z1298,Z4868,Z1298,Z1298⟩,⟨Z2137,(R (R Z5324 u22 22) u86 86),Z2137,Z2137⟩,⟨Z2995,(R (R Z6232 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),(R Z4124 u84 84),(R Z7374 u116 116),(R u65 Z434 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4982 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2301,(R (R (R Z5401 u22 22) u86 86) u106 106),Z2301,Z2301⟩,⟨(R u127 Z3165 127),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,(R (R Z4312 u22 22) u86 86),(R Z7689 u94 94),Z691⟩,⟨Z1750,(R (R Z5082 u22 22) u86 86),Z1750,Z1750⟩,⟨(R u49 Z2520 49),Z5652,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3317,(R Z6920 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z980,Z4728,(R Z7841 u116 116),Z980⟩,⟨Z1931,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1931,Z1931⟩,⟨(R Z2777 u22 22),(R Z5821 u106 106),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3614,Z7108,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R (R Z7242 u18 18) u82 82) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨Z2153,(R (R Z5342 u22 22) u86 86),Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z6556,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z484,(R (R (R Z4190 u22 22) u84 84) u86 86),Z7479,Z484⟩,⟨(R Z1495 u94 94),(R Z5010 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2340,Z5511,Z2340,Z2340⟩,⟨Z3215,(R Z6826 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4432,(R Z7726 u94 94),(R u79 Z743 79)⟩,⟨Z1821,(R Z5120 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2540 113),Z5722,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z1129,Z4758,Z1129,Z1129⟩,⟨Z1958,(R Z5236 u84 84),Z1958,Z1958⟩,⟨Z2806,Z5930,Z2806,Z2806⟩,⟨Z3649,Z7132,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7139 u99 99),(R u1 Z4 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5245 u84 84),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u63 Z2826 63),Z6008,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3883,(R (R (R Z7247 u18 18) u82 82) u94 94),(R u1 Z199 1)⟩,⟨Z1366,(R Z4910 u76 76),Z1366,Z1366⟩,⟨Z2159,(R (R Z5349 u22 22) u86 86),Z2159,Z2159⟩,⟨(R u127 Z3056 127),(R Z6588 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4202 u84 84),(R Z7583 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1503,(R Z5015 u76 76),Z1503,Z1503⟩,⟨Z2345,(R Z5525 u106 106),Z2345,Z2345⟩,⟨(R Z3226 u94 94),(R Z6835 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4452,(R Z7735 u99 99),(R u79 Z748 79)⟩,⟨Z1828,Z5137,Z1828,Z1828⟩,⟨(R u49 Z2546 49),Z5730,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z6999 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,Z7169,(R u65 Z27 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4791 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2036 40),(R Z5267 u84 84),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u88 Z2900 88),Z6122,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4024 u106 106),(R (R Z7267 u18 18) u82 82),(R Z273 u22 22)⟩,⟨Z1394,(R (R Z4935 u76 76) u84 84),Z1394,Z1394⟩,⟨(R Z2241 u99 99),(R (R Z5367 u22 22) u86 86),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3096,Z6712,Z3096,Z3096⟩⟩,⟨⟨Z587,(R (R Z4254 u22 22) u86 86),Z7644,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5039 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2364 48),Z5556,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4578,(R Z7760 u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1871,Z5162,Z1871,Z1871⟩,⟨Z2666,(R Z5768 u106 106),Z2666,Z2666⟩,⟨Z3498,(R (R Z7040 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R (R (R Z7191 u18 18) u82 82) u94 94),(R u65 Z70 65)⟩,⟨Z1282,Z4848,Z1282,Z1282⟩,⟨Z2096,(R (R Z5297 u84 84) u106 106),Z2096,Z2096⟩,⟨Z2965,(R (R Z6194 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z349,(R Z4086 u76 76),Z7295,Z349⟩,⟨Z1410,(R Z4966 u76 76),Z1410,Z1410⟩,⟨(R u48 Z2260 48),(R (R Z5387 u22 22) u86 86),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3127 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7674,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5609,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z960,(R Z4652 u106 106),Z7808,Z960⟩,⟨Z1919,Z5190,Z1919,Z1919⟩,⟨(R u113 Z2732 113),(R Z5797 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,Z7062,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3858,(R (R (R Z7229 u18 18) u82 82) u99 99),Z158⟩,⟨Z1311,Z4877,Z1311,Z1311⟩,⟨Z2142,(R (R Z5330 u22 22) u86 86),Z2142,Z2142⟩,⟨Z3009,Z6420,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),Z4140,Z7391,(R u65 Z447 65)⟩,⟨Z1455,(R Z4991 u76 76),Z1455,Z1455⟩,⟨Z2314,(R (R Z5409 u22 22) u86 86),Z2314,Z2314⟩,⟨Z3195,Z6767,Z3195,Z3195⟩⟩,⟨⟨Z710,(R Z4344 u106 106),(R Z7696 u94 94),Z710⟩,⟨(R Z1762 u106 106),Z5092,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2528 113),Z5679,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z6966 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R Z1046 u22 22),(R Z4740 u76 76),(R Z7852 u116 116),(R Z1046 u22 22)⟩,⟨(R u40 Z1936 40),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2787,(R Z5838 u106 106),Z2787,Z2787⟩,⟨Z3620,Z7116,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z7147,(R u1 Z8 1)⟩,⟨(R u88 Z1159 88),(R Z4774 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1978 40),(R Z5250 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2841 127),(R Z6032 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3980,(R (R Z7252 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1375,(R Z4918 u76 76),Z1375,Z1375⟩,⟨Z2203,(R (R Z5353 u22 22) u86 86),Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z6612,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4210 u84 84),Z7619,(R u15 Z518 15)⟩,⟨Z1510,(R Z5021 u76 76),Z1510,Z1510⟩,⟨(R u48 Z2350 48),Z5533,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3232 63),Z6842,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4480,(R Z7740 u99 99),(R u79 Z752 79)⟩,⟨Z1832,Z5143,Z1832,Z1832⟩,⟨(R u113 Z2573 113),Z5750,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3439,(R Z7011 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R (R Z7175 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1235,(R (R Z4797 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u40 Z2040 40),(R Z5274 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2921 49),Z6140,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4048,(R (R Z7279 u18 18) u82 82),(R u15 Z315 15)⟩,⟨Z1398,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1398,Z1398⟩,⟨Z2246,(R (R Z5372 u22 22) u86 86),Z2246,Z2246⟩,⟨Z3107,(R (R Z6720 u70 70) u94 94),Z3107,Z3107⟩⟩,⟨⟨Z591,(R (R Z4262 u22 22) u86 86),(R Z7649 u116 116),Z591⟩,⟨Z1618,(R Z5050 u76 76),Z1618,Z1618⟩,⟨Z2368,Z5565,Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R Z6881 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4593 u106 106),Z7765,(R u79 Z792 79)⟩,⟨Z1894,Z5167,Z1894,Z1894⟩,⟨Z2671,(R Z5773 u106 106),Z2671,Z2671⟩,⟨Z3517,(R (R (R Z7044 u18 18) u82 82) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R (R (R Z7199 u18 18) u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z1287,(R Z4852 u106 106),Z1287,Z1287⟩,⟨Z2122,(R (R Z5313 u22 22) u86 86),Z2122,Z2122⟩,⟨Z2981,(R (R Z6212 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u88 Z385 88),(R Z4098 u76 76),Z7333,(R u88 Z385 88)⟩,⟨Z1414,(R Z4971 u76 76),Z1414,Z1414⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5391 u22 22) u86 86),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,(R (R Z4294 u22 22) u86 86),(R Z7682 u116 116),Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5075 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z5618 u106 106),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3291 127),(R (R (R Z6912 u18 18) u70 70) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4668 u106 106),Z7813,(R Z964 u84 84)⟩,⟨Z1924,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z5804,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7095,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3863,(R (R Z7234 u18 18) u82 82),Z164⟩,⟨Z1330,Z4882,Z1330,Z1330⟩,⟨Z2146,(R (R Z5334 u22 22) u86 86),Z2146,Z2146⟩,⟨(R Z3015 u106 106),(R Z6496 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z455,Z4160,(R Z7423 u94 94),Z455⟩,⟨Z1470,(R Z5002 u76 76),Z1470,Z1470⟩,⟨Z2327,(R (R Z5416 u22 22) u86 86),Z2327,Z2327⟩,⟨Z3199,(R Z6790 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4372,(R Z7708 u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1786,Z5105,Z1786,Z1786⟩,⟨(R u113 Z2532 113),Z5709,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z6977 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z1065,(R Z4748 u76 76),Z1065,Z1065⟩,⟨(R u40 Z1940 40),(R Z5226 u84 84),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2796,(R Z5846 u106 106),Z2796,Z2796⟩,⟨Z3637,(R Z7120 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7159,(R u65 Z19 65)⟩,⟨Z1167,(R Z4781 u84 84),Z1167,Z1167⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5257 u84 84),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6072 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3992,(R (R Z7256 u18 18) u82 82),(R u65 Z239 65)⟩,⟨Z1382,(R (R Z4923 u76 76) u84 84),Z1382,Z1382⟩,⟨(R Z2214 u47 47),(R (R Z5358 u22 22) u86 86),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3082,Z6656,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4226 u84 84) u106 106),(R Z7635 u94 94),(R u79 Z550 79)⟩,⟨Z1519,(R Z5026 u76 76),Z1519,Z1519⟩,⟨Z2354,Z5540,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z6851 u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,Z4496,Z7746,Z758⟩,⟨(R u40 Z1837 40),Z5149,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2597 49),(R Z5754 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7022 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R (R Z7179 u18 18) u82 82) u99 99),(R u1 Z36 1)⟩,⟨Z1262,Z4817,Z1262,Z1262⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5282 u84 84),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2946 113),Z6168,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R (R Z7284 u18 18) u82 82) u116 116),(R u79 Z331 79)⟩,⟨Z1402,(R (R (R Z4943 u22 22) u76 76) u86 86),Z1402,Z1402⟩,⟨Z2250,(R (R Z5376 u22 22) u86 86),Z2250,Z2250⟩,⟨Z3116,(R (R Z6731 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4271 u22 22) u86 86),(R (R Z7657 u99 99) u116 116),(R u15 Z634 15)⟩,⟨Z1629,(R Z5059 u84 84),Z1629,Z1629⟩,⟨Z2384,(R Z5571 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6891 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4612,(R Z7786 u99 99),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1901,(R Z5172 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2701 49),Z5786,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,(R (R Z7049 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R (R (R Z7218 u18 18) u82 82) u99 99),(R u65 Z115 65)⟩,⟨Z1292,(R Z4861 u106 106),Z1292,Z1292⟩,⟨(R Z2133 u106 106),(R (R Z5318 u22 22) u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2989,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u76 76),Z7356,(R u1 Z414 1)⟩,⟨Z1433,(R Z4977 u76 76),Z1433,Z1433⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z5397 u22 22) u86 86) u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3162 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,(R (R Z4306 u22 22) u86 86),(R Z7686 u116 116),Z688⟩,⟨Z1735,(R (R Z5079 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2510 49),(R Z5633 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z969,Z4700,Z7835,Z969⟩,⟨(R u40 Z1928 40),(R (R (R Z5198 u22 22) u84 84) u86 86),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2753,(R Z5817 u106 106),Z2753,Z2753⟩,⟨Z3602,(R Z7104 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3873,(R (R (R Z7238 u18 18) u82 82) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1338 u82 82),(R Z4887 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2150,(R (R Z5339 u22 22) u86 86),Z2150,Z2150⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,Z4180,Z7432,Z475⟩,⟨Z1492,(R Z5006 u76 76),Z1492,Z1492⟩,⟨Z2331,Z5470,Z2331,Z2331⟩,⟨Z3209,(R Z6820 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),Z4420,(R Z7723 u94 94),(R u15 Z731 15)⟩,⟨Z1818,Z5112,Z1818,Z1818⟩,⟨(R u113 Z2536 113),Z5717,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R Z6981 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R Z1072 u86 86),Z4754,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1944,(R Z5232 u84 84),Z1944,Z1944⟩,⟨(R Z2803 u86 86),Z5882,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3644,(R Z7127 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7163,(R u65 Z23 65)⟩,⟨(R u88 Z1218 88),(R (R Z4786 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2029 u99 99),(R (R Z5261 u84 84) u106 106),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u40 Z2871 40),(R Z6096 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z269,Z4008,(R (R (R (R Z7262 u18 18) u82 82) u99 99) u116 116),Z269⟩,⟨Z1389,(R (R Z4928 u76 76) u84 84),Z1389,Z1389⟩,⟨(R Z2236 u99 99),(R (R Z5363 u22 22) u86 86),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3091,Z6676,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R Z4244 u84 84),(R (R Z7640 u94 94) u116 116),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5030 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2360 48),Z5551,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3250 127),Z6857,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4544,(R Z7756 u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5157,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z5763,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7032 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R (R Z7185 u18 18) u82 82) u116 116),(R u1 Z42 1)⟩,⟨Z1268,Z4823,Z1268,Z1268⟩,⟨(R u40 Z2053 40),(R Z5289 u84 84),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2955 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4072 u76 76),(R (R Z7289 u18 18) u82 82),(R u79 Z341 79)⟩,⟨Z1406,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1406,Z1406⟩,⟨(R u48 Z2254 48),(R (R Z5382 u22 22) u86 86),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3121 u116 116),Z6742,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4278 u22 22) u86 86),(R Z7664 u116 116),(R u79 Z648 79)⟩,⟨(R u88 Z1650 88),(R Z5065 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5600,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z917,Z4632,(R (R Z7794 u99 99) u116 116),Z917⟩,⟨Z1912,(R Z5177 u106 106),Z1912,Z1912⟩,⟨(R u49 Z2712 49),Z5791,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3553,Z7053,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R (R Z7225 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z1300,(R Z4869 u106 106),Z1300,Z1300⟩,⟨Z2138,(R (R Z5325 u22 22) u86 86),Z2138,Z2138⟩,⟨Z2998,Z6301,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4126 u22 22) u86 86),Z7383,(R u65 Z437 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z4983 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2302,(R (R (R Z5402 u22 22) u86 86) u106 106),Z2302,Z2302⟩,⟨(R u127 Z3166 127),(R (R Z6762 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,Z4320,(R Z7691 u94 94),Z693⟩,⟨Z1751,(R (R Z5083 u22 22) u86 86),Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z5654,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z6924 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z990,(R Z4733 u76 76),(R Z7843 u116 116),Z990⟩,⟨Z1932,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z5825,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3615,(R Z7109 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3879,(R (R (R Z7243 u18 18) u82 82) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1343,Z4902,Z1343,Z1343⟩,⟨Z2154,(R (R Z5343 u22 22) u86 86),Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z6568,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,(R (R (R Z4191 u22 22) u84 84) u86 86),Z7485,Z491⟩,⟨(R Z1496 u94 94),(R Z5011 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2341,(R Z5514 u106 106),Z2341,Z2341⟩,⟨Z3217,Z6827,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z744 79),Z4436,(R Z7728 u94 94),(R u79 Z744 79)⟩,⟨Z1822,Z5127,Z1822,Z1822⟩,⟨Z2541,Z5723,Z2541,Z2541⟩,⟨Z3412,(R (R Z6990 u70 70) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z1141,Z4760,Z1141,Z1141⟩,⟨Z1967,(R Z5237 u84 84),Z1967,Z1967⟩,⟨(R u63 Z2814 63),(R Z5956 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7133,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7143 u99 99),(R u1 Z5 1)⟩,⟨(R Z1154 u24 24),(R Z4770 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1975 u70 70),(R Z5246 u84 84),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u127 Z2834 127),Z6016,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R (R (R Z7248 u18 18) u82 82) u99 99),(R u1 Z200 1)⟩,⟨Z1369,(R Z4911 u76 76),Z1369,Z1369⟩,⟨Z2162,(R (R Z5350 u22 22) u86 86),Z2162,Z2162⟩,⟨(R u127 Z3057 127),(R Z6597 u99 99),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4204 u84 84),(R Z7587 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1504,(R Z5018 u76 76),Z1504,Z1504⟩,⟨Z2347,Z5529,Z2347,Z2347⟩,⟨(R Z3227 u94 94),(R (R Z6836 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4460,(R Z7736 u99 99),(R u79 Z749 79)⟩,⟨(R u40 Z1829 40),Z5139,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2547 49),Z5731,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R (R Z7007 u70 70) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7170 u116 116),(R u65 Z28 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2037 40),(R Z5268 u84 84),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6128 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z300,Z4028,(R (R (R Z7269 u18 18) u82 82) u116 116),Z300⟩,⟨Z1395,(R (R Z4936 u76 76) u84 84),Z1395,Z1395⟩,⟨Z2242,(R (R Z5368 u22 22) u86 86),Z2242,Z2242⟩,⟨Z3097,(R Z6713 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z588,(R (R Z4258 u22 22) u86 86),Z7646,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5040 u76 76) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2365,Z5558,Z2365,Z2365⟩,⟨(R u127 Z3255 127),Z6874,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4580,Z7761,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1873,Z5164,Z1873,Z1873⟩,⟨Z2667,(R Z5769 u106 106),Z2667,Z2667⟩,⟨Z3505,(R (R Z7041 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3797,(R (R Z7192 u18 18) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1283,Z4849,Z1283,Z1283⟩,⟨Z2107,(R Z5310 u84 84),Z2107,Z2107⟩,⟨Z2977,(R (R Z6196 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z353,(R Z4088 u76 76),(R Z7296 u94 94),Z353⟩,⟨Z1411,(R Z4968 u76 76),Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R (R Z5388 u22 22) u86 86),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3128 63),(R (R Z6749 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4288 u22 22) u86 86) u106 106),Z7677,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5611,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R (R Z6908 u18 18) u70 70) u82 82) u99 99),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z961,(R Z4656 u106 106),(R Z7809 u116 116),Z961⟩,⟨Z1920,Z5191,Z1920,Z1920⟩,⟨(R u113 Z2733 113),(R Z5799 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z7063,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R (R Z7230 u18 18) u82 82),Z159⟩,⟨Z1317,Z4878,Z1317,Z1317⟩,⟨Z2143,(R (R Z5331 u22 22) u86 86),Z2143,Z2143⟩,⟨(R Z3012 u106 106),Z6444,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4144,Z7413,(R u65 Z449 65)⟩,⟨Z1456,(R Z4996 u76 76),Z1456,Z1456⟩,⟨(R Z2318 u47 47),(R (R Z5410 u22 22) u86 86),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3196,Z6769,Z3196,Z3196⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4352,(R (R Z7700 u94 94) u99 99),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1763 u106 106),(R Z5095 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2529 113),Z5706,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R (R Z6971 u70 70) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4743 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z1937 40),(R Z5222 u84 84),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2790,(R Z5840 u106 106),Z2790,Z2790⟩,⟨Z3632,Z7117,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,Z7148,(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R Z4775 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1980 40),(R (R Z5251 u84 84) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2846 127),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u84 84),(R (R Z7253 u18 18) u82 82),(R u65 Z233 65)⟩,⟨Z1376,(R Z4919 u76 76),Z1376,Z1376⟩,⟨Z2204,(R (R Z5354 u22 22) u86 86),Z2204,Z2204⟩,⟨Z3068,Z6616,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),(R Z4212 u84 84),Z7622,(R u15 Z519 15)⟩,⟨Z1512,(R (R Z5022 u76 76) u106 106),Z1512,Z1512⟩,⟨(R u48 Z2351 48),Z5534,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3233 63),Z6843,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4484,Z7742,(R u79 Z754 79)⟩,⟨Z1834,Z5145,Z1834,Z1834⟩,⟨(R u113 Z2575 113),Z5751,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z7012 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7176 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1236,(R (R Z4798 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5275 u84 84),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2932 49),Z6148,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4052 u76 76),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u15 Z318 15)⟩,⟨Z1399,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1399,Z1399⟩,⟨(R u48 Z2247 48),(R (R Z5373 u22 22) u86 86),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R Z6727 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z618,(R (R Z4264 u22 22) u86 86),Z7650,Z618⟩,⟨Z1619,(R Z5054 u76 76),Z1619,Z1619⟩,⟨Z2373,(R Z5566 u106 106),Z2373,Z2373⟩,⟨(R u127 Z3259 127),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4596 u106 106),(R Z7767 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1896,Z5169,Z1896,Z1896⟩,⟨Z2672,Z5776,Z2672,Z2672⟩,⟨Z3521,(R (R Z7045 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R (R Z7215 u18 18) u82 82),(R u1 Z101 1)⟩,⟨Z1288,Z4858,Z1288,Z1288⟩,⟨Z2128,(R (R Z5315 u22 22) u86 86),Z2128,Z2128⟩,⟨Z2984,(R (R Z6214 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u88 Z396 88),(R Z4100 u76 76),Z7341,(R u88 Z396 88)⟩,⟨Z1421,(R (R Z4972 u76 76) u106 106),Z1421,Z1421⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5394 u22 22) u86 86),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z679,(R (R Z4296 u22 22) u86 86),Z7683,Z679⟩,⟨Z1712,(R (R Z5076 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z5625 u106 106),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u127 Z3292 127),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4672 u106 106),Z7814,(R Z965 u84 84)⟩,⟨(R u40 Z1925 40),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2744 113),Z5810,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7096 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3864,(R (R (R Z7235 u18 18) u82 82) u116 116),Z165⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4883 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2147,(R (R Z5335 u22 22) u86 86),Z2147,Z2147⟩,⟨(R Z3016 u106 106),(R Z6512 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z459,(R Z4164 u106 106),Z7424,Z459⟩,⟨Z1471,(R Z5003 u76 76),Z1471,Z1471⟩,⟨Z2328,(R (R Z5417 u22 22) u86 86),Z2328,Z2328⟩,⟨Z3200,(R Z6815 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4392,(R (R Z7709 u94 94) u116 116),(R (R Z722 u70 70) u94 94)⟩,⟨Z1787,Z5106,Z1787,Z1787⟩,⟨(R u113 Z2533 113),(R Z5710 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z6978 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z1069,(R Z4749 u76 76),Z1069,Z1069⟩,⟨Z1941,(R Z5227 u84 84),Z1941,Z1941⟩,⟨Z2800,(R Z5850 u106 106),Z2800,Z2800⟩,⟨Z3639,(R Z7122 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z7160 u116 116),(R u65 Z20 65)⟩,⟨Z1181,(R Z4783 u84 84),Z1181,Z1181⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5258 u84 84),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u127 Z2852 127),(R Z6080 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3996,(R (R (R Z7257 u18 18) u82 82) u99 99),(R Z244 u70 70)⟩,⟨Z1383,(R (R Z4924 u76 76) u84 84),Z1383,Z1383⟩,⟨Z2218,(R (R Z5360 u22 22) u86 86),Z2218,Z2218⟩,⟨Z3085,Z6660,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4228 u84 84) u106 106),(R Z7637 u94 94),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),(R Z5027 u76 76),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2355,Z5543,Z2355,Z2355⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6853 u99 99) u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4504,Z7747,(R u15 Z759 15)⟩,⟨Z1859,(R Z5150 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2598 49),Z5758,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7027 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R (R Z7180 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z1264,Z4818,Z1264,Z1264⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5283 u84 84),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2947 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7285 u18 18) u82 82),(R u79 Z334 79)⟩,⟨Z1403,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1403,Z1403⟩,⟨Z2251,(R (R Z5379 u22 22) u86 86),Z2251,Z2251⟩,⟨(R Z3118 u116 116),Z6736,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4272 u22 22) u86 86),(R Z7658 u99 99),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),(R Z5060 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2394,Z5574,Z2394,Z2394⟩,⟨Z3264,(R Z6895 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4620,(R Z7787 u99 99),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1905,(R Z5173 u106 106),Z1905,Z1905⟩,⟨(R u49 Z2705 49),Z5787,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3539,(R (R (R Z7050 u18 18) u82 82) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R (R Z7222 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z1294,Z4865,Z1294,Z1294⟩,⟨(R Z2134 u106 106),(R (R Z5319 u22 22) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2990,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),Z7358,(R u1 Z415 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4980 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2295,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z6759 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,(R (R Z4308 u22 22) u86 86),Z7687,Z689⟩,⟨Z1736,(R (R Z5080 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u49 Z2514 49),Z5640,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z6917 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z978,Z4708,Z7836,Z978⟩,⟨Z1929,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1929,Z1929⟩,⟨Z2767,(R Z5818 u106 106),Z2767,Z2767⟩,⟨Z3603,Z7106,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3874,(R (R (R (R Z7239 u18 18) u82 82) u94 94) u99 99),(R Z189 u76 76)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4888 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2151,(R (R Z5340 u22 22) u86 86),Z2151,Z2151⟩,⟨(R u63 Z3025 63),Z6548,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,Z4188,Z7449,Z478⟩,⟨Z1493,(R Z5007 u76 76),Z1493,Z1493⟩,⟨Z2338,(R Z5488 u106 106),Z2338,Z2338⟩,⟨Z3211,Z6821,Z3211,Z3211⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4424,(R (R Z7724 u94 94) u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1819 40),Z5114,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2537 113),(R Z5718 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z6987 u70 70) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R Z1074 u86 86),Z4756,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1955,(R Z5234 u84 84),Z1955,Z1955⟩,⟨(R Z2804 u86 86),(R (R Z5886 u18 18) u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3645,(R Z7128 u99 99),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7164 u116 116),(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),(R (R Z4788 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5263 u84 84),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2873 40),(R Z6100 u70 70),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z270 u22 22),Z4012,(R (R (R Z7263 u18 18) u82 82) u99 99),(R Z270 u22 22)⟩,⟨Z1390,(R (R Z4929 u76 76) u84 84),Z1390,Z1390⟩,⟨(R Z2237 u99 99),(R (R Z5364 u22 22) u86 86),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3092,Z6684,Z3092,Z3092⟩⟩,⟨⟨(R Z562 u76 76),(R Z4246 u84 84),(R Z7641 u94 94),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5033 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2361 48),(R Z5552 u106 106),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3251 127),(R Z6860 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4548,Z7757,(R u15 Z763 15)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5158 u106 106),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R Z2645 u99 99) u116 116),Z5765,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3464,(R (R Z7034 u70 70) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R (R Z7186 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1273,Z4825,Z1273,Z1273⟩,⟨Z2083,(R Z5290 u84 84),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4076 u76 76),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u79 Z343 79)⟩,⟨Z1407,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1407,Z1407⟩,⟨(R u48 Z2255 48),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3122 u116 116),Z6744,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4280 u22 22) u86 86),Z7665,(R u79 Z656 79)⟩,⟨(R Z1655 u94 94),(R (R Z5066 u84 84) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2399 u106 106),Z5605,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3268 63),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z922,Z4640,Z7803,Z922⟩,⟨Z1913,Z5178,Z1913,Z1913⟩,⟨(R u49 Z2719 49),Z5793,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,Z7055,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3847,(R (R Z7226 u18 18) u82 82),(R Z139 u99 99)⟩,⟨Z1301,Z4873,Z1301,Z1301⟩,⟨Z2139,(R (R Z5326 u22 22) u86 86),Z2139,Z2139⟩,⟨Z3002,Z6302,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4128 u22 22) u86 86),Z7387,(R u65 Z440 65)⟩,⟨Z1447,(R Z4988 u76 76),Z1447,Z1447⟩,⟨Z2303,(R (R Z5405 u22 22) u86 86),Z2303,Z2303⟩,⟨Z3175,(R (R Z6763 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z694,Z4324,(R Z7692 u94 94),Z694⟩,⟨(R Z1759 u106 106),(R (R Z5085 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2525 113),Z5655,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R Z6927 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4734 u76 76) u84 84),Z7845,(R Z995 u24 24)⟩,⟨Z1933,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1933,Z1933⟩,⟨(R Z2779 u22 22),Z5835,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3616,Z7112,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3880,(R (R (R Z7244 u18 18) u82 82) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1355,(R (R Z4904 u76 76) u84 84),Z1355,Z1355⟩,⟨Z2155,(R (R Z5344 u22 22) u86 86),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z6572 u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z502,(R (R (R Z4192 u22 22) u84 84) u86 86),(R Z7567 u94 94),Z502⟩,⟨(R Z1497 u94 94),(R Z5012 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,Z5518,Z2342,Z2342⟩,⟨Z3220,Z6828,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),Z4440,(R Z7729 u94 94),(R u79 Z745 79)⟩,⟨(R u40 Z1824 40),Z5129,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2542 49),Z5724,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3415,(R Z6993 u70 70),Z3415,Z3415⟩⟩,⟨⟨Z1142,(R Z4761 u106 106),Z1142,Z1142⟩,⟨(R Z1971 u104 104),(R Z5238 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2815 63),Z5960,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7134 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R Z7144 u99 99),(R u1 Z6 1)⟩,⟨(R u88 Z1156 88),(R Z4771 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5247 u84 84),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z2837 127),Z6024,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R (R Z7249 u18 18) u82 82),(R u1 Z201 1)⟩,⟨Z1370,(R Z4915 u76 76),Z1370,Z1370⟩,⟨Z2189,(R (R Z5351 u22 22) u86 86),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6600 u99 99),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4206 u84 84),Z7593,(R (R Z511 u76 76) u106 106)⟩,⟨Z1506,(R Z5019 u76 76),Z1506,Z1506⟩,⟨Z2348,Z5531,Z2348,Z2348⟩,⟨(R Z3228 u94 94),(R Z6837 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4464,(R Z7737 u99 99),(R u79 Z750 79)⟩,⟨(R u40 Z1830 40),Z5140,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2549 49),(R Z5733 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R Z7008 u70 70) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7171 u116 116),(R u65 Z29 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4794 u22 22) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5269 u84 84),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2912,Z6132,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R (R Z7271 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1396,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1396,Z1396⟩,⟨(R u48 Z2243 48),(R (R Z5370 u22 22) u86 86),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R (R (R Z6714 u18 18) u70 70) u82 82),Z3100,Z3100⟩⟩,⟨⟨Z589,(R (R Z4260 u22 22) u86 86),Z7647,Z589⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5044 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2366,(R Z5559 u106 106),Z2366,Z2366⟩,⟨(R u127 Z3256 127),(R Z6875 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4584,Z7762,(R u79 Z786 79)⟩,⟨Z1885,(R Z5165 u106 106),Z1885,Z1885⟩,⟨Z2668,(R Z5771 u106 106),Z2668,Z2668⟩,⟨Z3510,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7194 u18 18) u82 82),Z88⟩,⟨Z1285,Z4850,Z1285,Z1285⟩,⟨Z2108,(R Z5311 u84 84),Z2108,Z2108⟩,⟨Z2978,(R (R (R Z6200 u18 18) u82 82) u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u40 Z366 40),(R Z4092 u76 76),(R Z7321 u94 94),(R u40 Z366 40)⟩,⟨Z1412,(R Z4969 u76 76),Z1412,Z1412⟩,⟨Z2276,(R (R Z5389 u22 22) u86 86),Z2276,Z2276⟩,⟨(R u63 Z3138 63),(R (R Z6751 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,(R (R Z4290 u22 22) u86 86),Z7678,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5073 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z5614,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3273 63),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z962,(R Z4664 u106 106),Z7810,Z962⟩,⟨Z1922,Z5192,Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R Z5800 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3577,Z7067,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R (R Z7232 u18 18) u82 82),Z160⟩,⟨Z1318,Z4880,Z1318,Z1318⟩,⟨Z2144,(R (R Z5332 u22 22) u86 86),Z2144,Z2144⟩,⟨Z3013,Z6462,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z450 65),Z4152,Z7417,(R u65 Z450 65)⟩,⟨Z1464,(R Z5000 u76 76),Z1464,Z1464⟩,⟨(R Z2319 u47 47),(R (R Z5411 u22 22) u86 86),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3197,(R Z6770 u99 99),Z3197,Z3197⟩⟩,⟨⟨(R Z719 u70 70),Z4360,(R (R (R Z7702 u94 94) u99 99) u116 116),(R Z719 u70 70)⟩,⟨Z1770,Z5103,Z1770,Z1770⟩,⟨(R u113 Z2530 113),Z5707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6972 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z1063,(R (R Z4744 u76 76) u106 106),Z1063,Z1063⟩,⟨(R u40 Z1938 40),(R Z5224 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2791,(R Z5841 u106 106),Z2791,Z2791⟩,⟨Z3633,(R Z7118 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,Z7151,(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),(R Z4776 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1983 40),(R Z5255 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2847 127),(R Z6056 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3986 u22 22) u86 86),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u65 Z237 65)⟩,⟨Z1377,(R Z4920 u76 76),Z1377,Z1377⟩,⟨(R Z2210 u47 47),(R (R Z5355 u22 22) u86 86),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3071,Z6625,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),(R Z4216 u84 84),Z7629,(R u15 Z525 15)⟩,⟨Z1513,(R Z5023 u76 76),Z1513,Z1513⟩,⟨(R u48 Z2352 48),(R Z5535 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3237 63),Z6844,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4488 u106 106),Z7743,(R u79 Z755 79)⟩,⟨(R u40 Z1835 40),Z5146,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5752,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3452,(R Z7014 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R (R Z7177 u18 18) u82 82) u94 94),(R u65 Z34 65)⟩,⟨Z1259,Z4815,Z1259,Z1259⟩,⟨(R u40 Z2042 40),(R Z5277 u84 84),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2940 113),Z6152,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4054 u76 76) u84 84),(R (R Z7282 u18 18) u82 82),(R u15 Z320 15)⟩,⟨Z1400,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1400,Z1400⟩,⟨(R u48 Z2248 48),(R (R Z5374 u22 22) u86 86),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3110,(R (R Z6728 u70 70) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4266 u22 22) u86 86),Z7651,(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R Z5055 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2382,(R Z5567 u106 106),Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R Z6889 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4600,(R Z7770 u99 99),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1899,Z5170,Z1899,Z1899⟩,⟨Z2673,Z5777,Z2673,Z2673⟩,⟨Z3524,(R (R Z7047 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R (R (R Z7216 u18 18) u82 82) u94 94),(R u1 Z103 1)⟩,⟨Z1289,Z4859,Z1289,Z1289⟩,⟨(R Z2130 u106 106),(R (R Z5316 u22 22) u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,(R (R Z6216 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4104 u76 76),(R Z7351 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1424,(R Z4973 u76 76),Z1424,Z1424⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5395 u22 22) u86 86),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z6755 u18 18) u82 82) u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z681,(R (R Z4302 u22 22) u86 86),Z7684,Z681⟩,⟨Z1733,(R (R Z5077 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5629,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3294 127),(R (R (R (R Z6914 u18 18) u70 70) u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z966 u84 84),Z4684,Z7833,(R Z966 u84 84)⟩,⟨(R u40 Z1926 40),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2745 113),Z5814,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,Z7097,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z174,Z3866,(R (R Z7236 u18 18) u82 82),Z174⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4884 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2148,(R (R Z5337 u22 22) u86 86),Z2148,Z2148⟩,⟨(R Z3017 u106 106),(R Z6520 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z471,Z4168,Z7430,Z471⟩,⟨Z1490,(R Z5004 u76 76),Z1490,Z1490⟩,⟨Z2329,(R Z5424 u106 106),Z2329,Z2329⟩,⟨Z3201,(R Z6818 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4400,(R Z7718 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1788,(R Z5108 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2534 113),Z5714,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R (R Z6979 u70 70) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4751 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1942,(R (R Z5228 u84 84) u106 106),Z1942,Z1942⟩,⟨(R Z2801 u86 86),(R Z5852 u106 106),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3641,(R Z7123 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7161,(R u65 Z21 65)⟩,⟨(R u88 Z1216 88),(R (R Z4784 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2027 u104 104),(R Z5259 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6084 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z262,Z4000,(R (R (R Z7260 u18 18) u82 82) u99 99),Z262⟩,⟨Z1387,(R (R Z4926 u76 76) u84 84),Z1387,Z1387⟩,⟨Z2219,(R (R Z5361 u22 22) u86 86),Z2219,Z2219⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4232 u84 84),(R Z7638 u94 94),(R u79 Z555 79)⟩,⟨(R Z1526 u22 22),(R Z5028 u76 76),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2358,(R Z5544 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z6854 u99 99),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4512,Z7754,(R u15 Z760 15)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5151,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R Z5761 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R (R Z7028 u70 70) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7183 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z1265,(R Z4819 u106 106),Z1265,Z1265⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z5285 u84 84) u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2952 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4064 u76 76),(R (R Z7286 u18 18) u82 82),(R u79 Z335 79)⟩,⟨Z1404,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1404,Z1404⟩,⟨Z2252,(R (R Z5380 u22 22) u86 86),Z2252,Z2252⟩,⟨(R Z3119 u116 116),(R Z6737 u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4274 u22 22) u86 86),(R Z7659 u99 99),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R Z5061 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5598,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z6896 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4624 u106 106),(R (R Z7788 u99 99) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1906,(R Z5175 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2706 49),(R Z5789 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,(R (R Z7051 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R (R Z7223 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1295,Z4867,Z1295,Z1295⟩,⟨Z2135,(R (R (R Z5320 u22 22) u86 86) u106 106),Z2135,Z2135⟩,⟨Z2992,(R (R Z6228 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),(R Z4122 u84 84),Z7361,(R u1 Z426 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4981 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2300,(R (R (R Z5400 u22 22) u86 86) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z6760 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,(R (R Z4310 u22 22) u86 86),(R (R Z7688 u94 94) u99 99),Z690⟩,⟨Z1737,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2518 49),Z5650,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u112 112),(R Z6919 u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z979,Z4724,Z7839,Z979⟩,⟨Z1930,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1930,Z1930⟩,⟨(R Z2776 u22 22),(R Z5820 u106 106),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3613,(R Z7107 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3875,(R (R (R Z7240 u18 18) u82 82) u94 94),(R Z190 u84 84)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4892,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2152,(R (R Z5341 u22 22) u86 86),Z2152,Z2152⟩,⟨(R u63 Z3036 63),Z6552,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z483,(R (R (R Z4189 u22 22) u84 84) u86 86),Z7475,Z483⟩,⟨(R Z1494 u94 94),(R Z5009 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2339,Z5510,Z2339,Z2339⟩,⟨Z3214,Z6824,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),Z4428,(R Z7725 u94 94),(R u79 Z742 79)⟩,⟨Z1820,Z5117,Z1820,Z1820⟩,⟨(R u113 Z2538 113),Z5720,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z6988 u70 70) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z1075,Z4757,Z1075,Z1075⟩,⟨Z1956,(R Z5235 u84 84),Z1956,Z1956⟩,⟨(R Z2805 u86 86),Z5922,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3647,Z7131,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,Z7165,(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4789 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z2033 40),(R Z5265 u84 84),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2881 u24 24),(R (R Z6104 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z271 u22 22),Z4016,(R (R (R Z7264 u18 18) u82 82) u99 99),(R Z271 u22 22)⟩,⟨Z1392,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1392,Z1392⟩,⟨Z2238,(R (R Z5365 u22 22) u86 86),Z2238,Z2238⟩,⟨Z3094,Z6688,Z3094,Z3094⟩⟩,⟨⟨Z579,(R Z4248 u84 84),(R Z7642 u94 94),Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5034 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2362 48),Z5553,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3252 127),Z6862,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4558,Z7758,(R u15 Z764 15)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5159,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2664,Z5766,Z2664,Z2664⟩,⟨Z3465,(R (R Z7037 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R Z7187 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z1274,(R Z4831 u106 106),Z1274,Z1274⟩,⟨Z2084,(R (R Z5295 u84 84) u106 106),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u76 76),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u79 Z344 79)⟩,⟨Z1408,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1408,Z1408⟩,⟨Z2258,(R (R Z5384 u22 22) u86 86),Z2258,Z2258⟩,⟨(R Z3123 u116 116),(R Z6745 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4282 u22 22) u86 86),Z7666,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),Z5606,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z940,Z4648,Z7804,Z940⟩,⟨Z1917,Z5184,Z1917,Z1917⟩,⟨(R u113 Z2727 113),Z5794,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,(R Z7057 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3848,(R (R (R Z7227 u18 18) u82 82) u94 94),Z141⟩,⟨Z1304,Z4874,Z1304,Z1304⟩,⟨Z2140,(R (R Z5328 u22 22) u86 86),Z2140,Z2140⟩,⟨Z3004,Z6332,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z441 65),Z4132,Z7388,(R u65 Z441 65)⟩,⟨Z1452,(R Z4989 u76 76),Z1452,Z1452⟩,⟨Z2304,(R (R Z5406 u22 22) u86 86),Z2304,Z2304⟩,⟨Z3177,Z6764,Z3177,Z3177⟩⟩,⟨⟨Z695,Z4332,(R Z7693 u94 94),Z695⟩,⟨(R Z1760 u106 106),(R (R Z5086 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2526 113),Z5660,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z6928 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7846 u116 116),(R (R Z996 u18 18) u24 24)⟩,⟨Z1934,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1934,Z1934⟩,⟨Z2781,Z5836,Z2781,Z2781⟩,⟨Z3618,Z7114,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3881,(R (R (R (R Z7245 u18 18) u82 82) u94 94) u116 116),Z194⟩,⟨Z1356,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1356,Z1356⟩,⟨Z2156,(R (R (R Z5345 u22 22) u86 86) u106 106),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z6580 u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4196 u84 84),Z7568,(R Z506 u76 76)⟩,⟨Z1499,(R Z5013 u76 76),Z1499,Z1499⟩,⟨Z2343,Z5519,Z2343,Z2343⟩,⟨Z3224,(R Z6829 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z746 79),(R Z4444 u106 106),(R (R Z7730 u94 94) u116 116),(R u79 Z746 79)⟩,⟨(R u40 Z1825 40),Z5135,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2543 49),(R Z5725 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R Z6996 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z1145,Z4765,Z1145,Z1145⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5239 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z5964 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3663,Z7135,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39623 ok39623)
