import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 7305793440084505690132) (lf 57349)) (node (lf 778263) (lf 1117002666804314136) (lf 778263) (lf 778263)) (node (lf 46734412161093) (lf 1004403881100640264) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772246187) (lf 108864469794886) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677860873) (lf 3391835) (lf 945863679390810148) (lf 1677860873)) (node (lf 90067113590792198824411146) (lf 102266124582956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398212802) (lf 1098983321835044876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896979) (lf 7231790284410349322248) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 10940022812) (lf 93465468174378) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 1135006070465986612) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 129749620613156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 8707745983091911983112) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 85771570872336) (lf 120959432949820) (lf 5838921751)) (node (lf 3825655861) (lf 16107044960) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 122607492726834) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 990893082486964236) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1098959680724336660) (lf 1597575)) (node (lf 1564815) (lf 94568469331996) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 120959097962504) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507057873069) (lf 1062972121162809418) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033287691) (lf 3309923) (lf 1062964968028782628) (lf 5033287691)) (node (lf 1417261) (lf 981879282807177260) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 891794096455729172) (lf 13893198023) (lf 13893198023)) (node (lf 66528306159701) (lf 120955406155784) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 12080144436) (lf 828760194950823986) (lf 9731940489)) (node (lf 31339638579237) (lf 12214599734) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 1004413778718703654) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1098999264485212168) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 113259361976336) (lf 990900782826569796) (lf 1269787)) (node (lf 16644513972) (lf 963883575726948428) (lf 16644513972) (lf 16644513972)) (node (lf 7852597349) (lf 1004418177973239864) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 8707754992490189996044) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 120957687906340) (lf 4630683653)) (node (lf 1368227) (lf 10469605404) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 76972189581324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 129757136912479) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3178869) (lf 7453286337776762372134) (lf 24740957921293)) (node (lf 129753983303820) (lf 102266258800686) (lf 129753983303820) (lf 129753983303820)) (node (lf 131955221397648) (lf 1099000914557960212) (lf 131955221397648) (lf 131955221397648)) (node (lf 136905641320629) (lf 7305676339897124077576) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 1597524) (lf 1098999267303784498) (lf 12013707411)) (node (lf 64325524299813) (lf 981886979791339578) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 882810541734133802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824900668) (lf 828739301008506892) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1286173) (lf 1134986279256752144) (lf 120959567462470) (lf 1286173)) (node (lf 1126004372998013082) (lf 136347495694412) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274567) (lf 14764728380) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 828743699055018004) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 891813885987192868) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1080949679992766492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495625) (lf 882782499154460684) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132323242088) (lf 6789032397843495747592) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 774698310208405636) (lf 3359103) (lf 909818391173873702) (lf 774698310208405636)) (node (lf 16174669997) (lf 100067638165556) (lf 16174669997) (lf 16174669997)) (node (lf 133605361377491) (lf 108858027065380) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 990893082218528776) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 16913031292) (lf 8707755016679445807160) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 119860592590926) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 860288695843356722) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 747674510937079820) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 98961147199512) (lf 134155183489128) (lf 121506840682637)) (node (lf 1564735) (lf 14967078975) (lf 1564735) (lf 1564735)) (node (lf 8121098345) (lf 120959433957444) (lf 8121098345) (lf 8121098345)) (node (lf 3522845) (lf 801722101559345172) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3522863) (lf 8707745989688981749780) (lf 90119)) (node (lf 1319067) (lf 6443073560) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 882810539452432392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478765) (lf 1062972120894373958) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79174032212100) (lf 3318163) (lf 1098986069003108388) (lf 79174032212100)) (node (lf 102816082665643) (lf 11543412780) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 122605478903828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 666607518621007880) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 891806191687614506) (lf 7600842263877932630150)) (node (lf 133602945179827) (lf 1135006070466052148) (lf 133602945179827) (lf 133602945179827)) (node (lf 16577650887) (lf 134155384815652) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 8707754990291166740488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 6641602564839673528336) (lf 945866977925742652) (lf 14429642887)) (node (lf 8120639543) (lf 138554572243056) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 882782497342455820) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3277117) (lf 91263491948580) (lf 1335443)) (node (lf 2214830105) (lf 95667980976156) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 74773770788872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 120960372695122) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 3244397) (lf 134155183489060) (lf 11476770955)) (node (lf 33538124898317) (lf 1135001672419475500) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165199) (lf 1004413777510744084) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 6272640657369000624136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715081) (lf 13087719478) (lf 97863514685490) (lf 10805715081)) (node (lf 33538661834773) (lf 963870381587398710) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696389844703002650) (lf 105014501376038) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846315707) (lf 666609713080860684) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 9664462864) (lf 990902981849858116) (lf 3959644179)) (node (lf 67624059232307) (lf 119852807913548) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315693637) (lf 1062954527768805432) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 9002920912068589207564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 828760191729549348) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 10469769244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1004393985764278284) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 129755190755432) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217805837) (lf 3342709) (lf 7231952430489609371686) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 11677564974) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757764691) (lf 122606955348004) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205941) (lf 8707628889501600137224) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 14631329882) (lf 120958627577912) (lf 12013756563)) (node (lf 134702591025331) (lf 131954818023496) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103053766813) (lf 1004411579963850794) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 909804095509135372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537319477261) (lf 10469212184) (lf 945866979402203210) (lf 33537319477261)) (node (lf 68723570860085) (lf 113256140800078) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 6980100156) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 909808493555646484) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 101162049536036) (lf 13355786375)) (node (lf 7046750245) (lf 6862972516317008347180) (lf 7046750245) (lf 7046750245)) (node (lf 58829174317131) (lf 909832137485139980) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200706664) (lf 7453115184498247565320) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3539327) (lf 120957419978790) (lf 1171471)) (node (lf 16107552940) (lf 12080218164) (lf 16107552940) (lf 16107552940)) (node (lf 1089988771729391762) (lf 122609103093796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 882780298319200264) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237060) (lf 117653516156963) (lf 990907379091128376) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 138552290541646) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818464) (lf 882803389875388466) (lf 193520556818464) (lf 193520556818464)) (node (lf 1007711) (lf 765688906493804556) (lf 1007711) (lf 1007711))) (node (node (lf 990879889489084564) (lf 12482723864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564859) (lf 1004379691844468744) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 107759119622212) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 801722104512135188) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 8707773011286746021908) (lf 1106053)) (node (lf 1826977) (lf 113256140750872) (lf 1826977) (lf 1826977)) (node (lf 109964384813188) (lf 891787499385962504) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129722466349) (lf 120959835824202) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109960827576454) (lf 3473761) (lf 1098987168514752548) (lf 109960827576454)) (node (lf 129205167038635) (lf 131952938975276) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 1004396185324437524) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 765686706262540296) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 13087637548) (lf 9002920928561263624234) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 102266795671606) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 860288695038050342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 909801898499457032) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759301653) (lf 774698306382430224) (lf 120960372588604) (lf 31337759301653)) (node (lf 66524279119897) (lf 1080973869248512072) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 882810542673657912) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 76972793757708) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3547567) (lf 91266444738596) (lf 872488965)) (node (lf 6509830169) (lf 7379508363183486566428) (lf 6509830169) (lf 6509830169)) (node (lf 127007083520135) (lf 1098953083654234120) (lf 127007083520135) (lf 127007083520135)) (node (lf 1080994218402152620) (lf 122609640210514) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476885643) (lf 3285391) (lf 6567806593440074252326) (lf 11476885643)) (node (lf 59927477723173) (lf 94564443127852) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174932169) (lf 122610311659540) (lf 16174932169) (lf 16174932169)) (node (lf 64328208916533) (lf 7453232278088559411208) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1543675923) (lf 13423370312) (lf 7748515314347014651954) (lf 1543675923)) (node (lf 64324987412501) (lf 113262180548666) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1062940778773078054) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 7453151215494289850380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 900799095412162576) (lf 945863680867319876) (lf 12550643867)) (node (lf 94905178124557991190806554) (lf 981902372551442508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6778560549) (lf 107758515421244) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 120955675148300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882786900221427845) (lf 3244363) (lf 909824986230177828) (lf 882786900221427845)) (node (lf 56628540203047) (lf 900805692481929244) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281671176) (lf 801717705861644300) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911055) (lf 134148204068959) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 120957419618342) (lf 81000834017453136196747268)) (node (lf 16040452267) (lf 119858445107246) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 101161445556260) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863540) (lf 7748434226463977652232) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1220629) (lf 1597536) (lf 7305793459875714990136) (lf 1220629)) (node (lf 134152768102578) (lf 688204) (lf 134152768102578) (lf 134152768102578)) (node (lf 138553297944732) (lf 120959098241066) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131228) (lf 1062926485121433612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478020867438799962124) (lf 85768349646872) (lf 1098989367538286666) (lf 10478020867438799962124)) (node (lf 33538661785629) (lf 119853210615892) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720617126) (lf 129757338239036) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 1062930883167944724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 111055640952868) (lf 13355901063)) (node (lf 3825508361) (lf 810742496027377708) (lf 3825508361) (lf 3825508361)) (node (lf 58829979639883) (lf 120959097995276) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952557) (lf 8707493781512778776584) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 9664225296) (lf 8707664936990316838954) (lf 5301739535)) (node (lf 16107536528) (lf 119858847760436) (lf 16107536528) (lf 16107536528)) (node (lf 46734814781461) (lf 14765514788) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 120955406352392) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 10939531348) (lf 120958627938360) (lf 85771907383428)) (node (lf 135801968418967) (lf 16643981396) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 909832140035276850) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 765688909446594572) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 688152) (lf 270363) (lf 270363)) (node (lf 581699) (lf 74773166325768) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1098986074036666436) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 7748461254658811691028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 120956212019220) (lf 1597573)) (node (lf 1826971) (lf 138546787287064) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1004413776705437704) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630434348) (lf 111057654505546) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1812045835) (lf 3162467) (lf 1062960569982205988) (lf 1812045835)) (node (lf 8633913991695816810658) (lf 900814489917128748) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695823) (lf 122605479100436) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 882780298319003656) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 981891932693938220) (lf 1062942977796407338) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 12214435894) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2031830) (lf 882796792805621798) (lf 2031830) (lf 2031830)) (node (lf 8389615707) (lf 8707809033486695284744) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598996) (lf 100065222246416) (lf 134155183489084) (lf 10330428900450345598996)) (node (lf 136351858475188) (lf 963880277863219272) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990819) (lf 1004411580903374904) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 990899679556829196) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 93462515236900) (lf 1409392645)) (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 860268902083624972) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1098993770618060882) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3457393) (lf 765703203097755686) (lf 1155085)) (node (lf 11611234445) (lf 1135001672419639340) (lf 11611234445) (lf 11611234445)) (node (lf 16107815112) (lf 1062954525352886292) (lf 16107815112) (lf 16107815112)) (node (lf 112434528969722038816768052) (lf 6567806576947399835656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422740499) (lf 1597516) (lf 990902980641898546) (lf 3422740499)) (node (lf 31339638464533) (lf 136351925076026) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 860285396771553322) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 9002677717688710758412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 79171280273424) (lf 1062957271447568452) (lf 12550627467)) (node (lf 138001260044443) (lf 119853210615884) (lf 138001260044443) (lf 138001260044443)) (node (lf 134156258156740) (lf 111057050353724) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 9003074034455920082956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 1062947375842476068) (lf 4764803079)) (node (lf 127005875298439) (lf 981870486714155036) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512009) (lf 105012756185100) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 3416479) (lf 882796793409601574) (lf 86321394720901)) (node (lf 131403384971431) (lf 138550143057966) (lf 131403384971431) (lf 131403384971431)) (node (lf 102157552558725185994768402) (lf 107764957872164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 7231952413996934955016) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 16644333688) (lf 882806689014251576) (lf 46731190542357)) (node (lf 31339772796967) (lf 16107044940) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 1062942977796333610) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 6789149493632830849036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572230805) (lf 94563100622872) (lf 1098999269451268178) (lf 121506572230805)) (node (lf 11658617006051033448476) (lf 1135039055815114848) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8121032807) (lf 909834883244310596) (lf 8121032807) (lf 8121032807)) (node (lf 3473689) (lf 990883187419037716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1140924423) (lf 3359063) (lf 129749620326436) (lf 1140924423)) (node (lf 1333096278577676296) (lf 9297969755648862617644) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 99740291233316286277107722) (lf 76972794044428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 6272559592575707807752) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 1335320) (lf 828755796904312874) (lf 9731956871)) (node (lf 63225878470707) (lf 138550545711156) (lf 63225878470707) (lf 63225878470707)) (node (lf 1531287650685304852) (lf 6980100132) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 66528440393833) (lf 7453367386077380771848) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98966516703364) (lf 810727101253746704) (lf 1098979471933636664) (lf 98966516703364)) (node (lf 9076653869361651925142) (lf 14630518874) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 120959098306610) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 828739301277106188) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 16107044888) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 860280996443275272) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 945864779774967878) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 945837291111677972) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 7453367392674450538516) (lf 90117)) (node (lf 516111) (lf 5637767192) (lf 516111) (lf 516111)) (node (lf 46734412128261) (lf 74771019038728) (lf 46734412128261) (lf 46734412128261)) (node (lf 9224444023324234301610) (lf 108858631249990) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 40133852274697) (lf 3440987) (lf 120959432949796) (lf 40133852274697)) (node (lf 90068884532267570048622626) (lf 109962706092076) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 981897982089117834) (lf 1099000914021089292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896947) (lf 7305577260705321746440) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 10469531676) (lf 1062942977796046890) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 8043708256622689763380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134471) (lf 129757338239012) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 9002893888271801679880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 7379400270195359711248) (lf 107759119401020) (lf 12282159251)) (node (lf 31339772813337) (lf 16643981408) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 1062954527366152242) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 828739304229896204) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3522875) (lf 765703198936973348) (lf 1204363)) (node (lf 1826959) (lf 7379472334386467536924) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768226848834) (lf 120955406639112) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127639725) (lf 1098989372571549770) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033517067) (lf 3342691) (lf 1098993765584617508) (lf 5033517067)) (node (lf 33538124898341) (lf 94564443062316) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 1004411578487455764) (lf 16040714443) (lf 16040714443)) (node (lf 68727329415253) (lf 74773770305544) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805715085) (lf 13087703092) (lf 9002839868166017318962) (lf 10805715085)) (node (lf 31339638579221) (lf 131953610063926) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694859) (lf 945860936248999974) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 1062924286098735112) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 9664364560) (lf 891820485338775620) (lf 1946378251)) (node (lf 1531963) (lf 981897974504865868) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 105015709335608) (lf 7047258181) (lf 7047258181)) (node (lf 141304157634800) (lf 990902978091761676) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 93465468026916) (lf 4630814725)) (node (lf 1400995) (lf 113260167282716) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 122604942032908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 129757339156588) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 3228021) (lf 801732000116785190) (lf 42333143965709)) (node (lf 1433647) (lf 837765193840148526) (lf 1433647) (lf 1433647)) (node (lf 16107765904) (lf 105014500835364) (lf 16107765904) (lf 16107765904)) (node (lf 139104664576181) (lf 7453250292487068925960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 14362632278) (lf 1098976173398753330) (lf 14161191059)) (node (lf 64325524299797) (lf 13422395464) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 882798991828877354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 76969840771084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944730714125) (lf 963849491537641488) (lf 1062970471626932294) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 138546787385420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 14967078972) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 81367887282196) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 909828284765110308) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 963856088607408156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646729) (lf 1004410478438940684) (lf 1646729) (lf 1646729)) (node (lf 1657386792662171752) (lf 630578718649188360) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774704907479523466) (lf 3383707) (lf 8707773021182350671910) (lf 774704907479523466)) (node (lf 16174669969) (lf 102266661453876) (lf 16174669969) (lf 16174669969)) (node (lf 120410953375891) (lf 122608834625572) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 828737105206640648) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237074) (lf 109956263641123) (lf 990902981044551736) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 13825212494) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1004403883919212594) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 8707610877302113878028) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 98962489376792) (lf 1099008059235991656) (lf 121506572181645)) (node (lf 516155) (lf 14966128703) (lf 516155) (lf 516155)) (node (lf 7584161865) (lf 120959433171012) (lf 7584161865) (lf 7584161865)) (node (lf 3359007) (lf 7231925398996240449556) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 891794097059708948) (lf 155659)) (node (lf 1319063) (lf 138546787221528) (lf 1319063) (lf 1319063)) (node (lf 97926681115943859833552900) (lf 882780300131205128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930661) (lf 1099000917913403462) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900799099506311300) (lf 3375457) (lf 120959567183908) (lf 900799099506311300)) (node (lf 96218878664843) (lf 117659287601196) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551710789) (lf 860278798225293332) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 981891931620196380) (lf 8707755008982864412714) (lf 1187857)) (node (lf 102816485367955) (lf 1080962874132398132) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430036119) (lf 860280998456541222) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 9002902895471056437256) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 94567664025616) (lf 120959835652156) (lf 14429905047)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 909804095509331980) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3309885) (lf 882796790993436708) (lf 1597587)) (node (lf 2214830097) (lf 7600842270470639566876) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 1062954524547579912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 122610312167506) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3260781) (lf 129749620686884) (lf 13624254603)) (node (lf 59927477723179) (lf 927836086876094508) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714383) (lf 945837291984273428) (lf 16040714383) (lf 16040714383)) (node (lf 66528306045013) (lf 6789149491433807593480) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1187977) (lf 12483584058) (lf 1098976173398392882) (lf 1187977)) (node (lf 64325524299827) (lf 100062001201206) (lf 64325524299827) (lf 64325524299827)) (node (lf 12765696389844702937114) (lf 91266445205542) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846250203) (lf 6124985642184786214924) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 131951059927056) (lf 909834883848290372) (lf 6107389979)) (node (lf 33539064422427) (lf 6443139148) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693605) (lf 1062972119954849848) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 990907376138338316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 97860561813540) (lf 10000375941)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 860280996711710732) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 129749620686943) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 828753597881057318) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 113261375242286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 105015306240036) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461493) (lf 801715504489578504) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 786467) (lf 101162049568824) (lf 14161240211)) (node (lf 134702322573461) (lf 136352864600136) (lf 134702322573461) (lf 134702322573461)) (node (lf 16913244378) (lf 909832139498405930) (lf 16913244378) (lf 16913244378)) (node (lf 141304224719069) (lf 945832893064970252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 85767007469592) (lf 120959835897930) (lf 33537050976269)) (node (lf 33539064438813) (lf 963883576398102606) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 14966128700) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 945837291111481364) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 1062950674377408548) (lf 11208351879)) (node (lf 3825524745) (lf 95669054717996) (lf 3825524745) (lf 3825524745)) (node (lf 43435877294091) (lf 909804096918732812) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194349) (lf 7748263089678137262088) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973579) (lf 878287698908119056) (lf 1062940778773151782) (lf 1140973579)) (node (lf 131953073684624) (lf 113261777895476) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089990970752647314) (lf 115461539381284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 891787497708158984) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 119852807847971) (lf 945857083797553208) (lf 99516339626131)) (node (lf 135802102669463) (lf 14630469716) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088922144) (lf 1004410480989077554) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 7231889365801174908940) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 13422362648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564855) (lf 666607518017028104) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 122608700686404) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 9002812830075578630164) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 990907376675209236) (lf 1138821)) (node (lf 1269911) (lf 1135020364117164056) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 1004411577682149384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792233005) (lf 122610312101962) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 109960827576452) (lf 3490145) (lf 945866977925742628) (lf 109960827576452)) (node (lf 129205167055019) (lf 136350985551916) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495254455082893380) (lf 860285395295158292) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16577880275) (lf 801715503818375176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 94568939356204) (lf 945849387216158762) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 837769591349788726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711868617) (lf 1004403883113906214) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 8707773004689676255240) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759285257) (lf 774698307187736592) (lf 115455700910140) (lf 31337759285257)) (node (lf 8120639513) (lf 1117002666804346952) (lf 8120639513) (lf 8120639513)) (node (lf 1925315) (lf 882806688410271800) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 1062926485121630220) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1062940778772611108) (lf 1409359877)) (node (lf 6509830161) (lf 810733701276532764) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 1098983321566609416) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399415980) (lf 1062964973599031378) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13624369291) (lf 3375473) (lf 765703200144965670) (lf 13624369291)) (node (lf 59926403915789) (lf 963864884700430380) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893181585) (lf 105013293416468) (lf 13893181585) (lf 13893181585)) (node (lf 112434676557187077582389332) (lf 990883186613731336) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812111379) (lf 622627) (lf 990899682106966066) (lf 1812111379)) (node (lf 33538930286629) (lf 12482936890) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 1062972118746890278) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 7748299120674179547148) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 900799096754339856) (lf 120959433244740) (lf 14698127515)) (node (lf 102816351084699) (lf 117654187327564) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 122608700391484) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1062970467734618124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3260747) (lf 945853783786012708) (lf 1105927)) (node (lf 100617059360903) (lf 900805693824106524) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512069) (lf 860288693293219852) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 134155384815720) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098436) (lf 3187075) (lf 91266444918822) (lf 81000834017453136398098436)) (node (lf 11745419407) (lf 11677728814) (lf 11745419407) (lf 11745419407)) (node (lf 63227757748243) (lf 122607894986788) (lf 63227757748243) (lf 63227757748243)) (node (lf 1117027414004498612) (lf 990889783683596296) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46730922074131) (lf 16107462768) (lf 7453367412465659838520) (lf 46730922074131)) (node (lf 134152566751380) (lf 14362001484) (lf 134152566751380) (lf 134152566751380)) (node (lf 138553297944732) (lf 122610311839786) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975724) (lf 1098955282677268492) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10478020865789331144716) (lf 810742494416699416) (lf 9003074068540780544074) (lf 10478020865789331144716)) (node (lf 68723570810925) (lf 131948912312404) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243913) (lf 134155384815676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375385) (lf 1098959680723779604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 115454224334884) (lf 13356032135)) (node (lf 7046897701) (lf 7600869300864496861228) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233317385855918146) (lf 120955675074572) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17248952557) (lf 9002641686692668473352) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239499) (lf 13087408144) (lf 828755793951522858) (lf 3154239499)) (node (lf 1466419) (lf 12080382004) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 14764728356) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 74773770502152) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703378) (lf 117658683703382) (lf 1062970470687408184) (lf 98966516703378)) (node (lf 135801968320663) (lf 16912449620) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 909824987639660594) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 8707628891700623392780) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 14362001432) (lf 270359) (lf 270359)) (node (lf 614467) (lf 122604673597448) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1099000917779185732) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 990893083023835156) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1062970468271489044) (lf 1138823)) (node (lf 1237135) (lf 981902372551442456) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 945860934235734024) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824868412175078228012) (lf 122609103339594) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2885787659) (lf 3195235) (lf 1098989367538040868) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 927836086473424940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 882810540257738772) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 891787497707962376) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 11678277678) (lf 1098971775352242218) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 113261912113206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751560) (lf 1004410480183771174) (lf 16644751560) (lf 16644751560)) (node (lf 8389615675) (lf 9002956938666584981512) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 102264245534736) (lf 129749620686908) (lf 10330428896601853558792)) (node (lf 136351858475188) (lf 981894676372734024) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 909832140437930040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 882782499758440460) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 882798990016725028) (lf 2483134469)) (node (lf 319523) (lf 819740899725983772) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 666609717040283660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211051) (lf 1099000918718709842) (lf 7584211051) (lf 7584211051))) (node (node (lf 42332338626571) (lf 3482023) (lf 8707628905994274553894) (lf 42332338626571)) (node (lf 15906218155) (lf 6862999539014284247086) (lf 15906218155) (lf 15906218155)) (node (lf 13826064528) (lf 1062930883168428052) (lf 13826064528) (lf 13826064528)) (node (lf 112434676543674628493180980) (lf 6789167505832317108232) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570453523) (lf 13825761358) (lf 909824988243640370) (lf 5570453523)) (node (lf 64325255864357) (lf 138550948364346) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855771) (lf 1004400584847409194) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619436) (lf 747674506507878412) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111115) (lf 1080943082922934288) (lf 1098986069003403332) (lf 14698111115)) (node (lf 855786745484361882) (lf 1080983764853276748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 122609103093820) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 747678904554389524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1098976173398310948) (lf 2617368583)) (node (lf 819750800901554310) (lf 85768350040092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 76972189777932) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 630578717038575624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293082253) (lf 3441021) (lf 8707745999584586399782) (lf 95118293082253)) (node (lf 131403384938639) (lf 95663954690094) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 107758515421220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 7305739390291907379208) (lf 8121147507) (lf 8121147507))) (node (node (lf 46730922074117) (lf 16643981379) (lf 8707746009480191049784) (lf 46730922074117)) (node (lf 93694038668630720082395158) (lf 16643981388) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 1062972119015325738) (lf 778331) (lf 778331)) (node (lf 1153060609204256988) (lf 747674507984289804) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572230797) (lf 11677319192) (lf 1062964968028962898) (lf 121506572230797)) (node (lf 11658900734477227950124) (lf 9298276037806919712880) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7047274569) (lf 1004413780731969604) (lf 7047274569) (lf 7047274569)) (node (lf 3490073) (lf 8707610881700160389140) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677795335) (lf 3408215) (lf 134148203708452) (lf 1677795335)) (node (lf 1333122668064702472) (lf 6863008545114027376684) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 99740291233317385788735498) (lf 122604942589964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255348851) (lf 6567707497755597504520) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745239183) (lf 548888) (lf 8707691958588081111082) (lf 11745239183)) (node (lf 63225610002451) (lf 98961684267060) (lf 63225610002451) (lf 63225610002451)) (node (lf 1531287650685190164) (lf 14966128676) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 66528306077753) (lf 7748515291257270468616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 9663873040) (lf 9003074058645175894072) (lf 1237015)) (node (lf 9076653869361651826838) (lf 131956025983066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 120958225211442) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 7231952416195958210572) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 16643981336) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 860285394489851912) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 81370840268820) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 990899680093700116) (lf 155653)) (node (lf 778255) (lf 117653516156952) (lf 778255) (lf 778255)) (node (lf 97926090784102505085681668) (lf 105012487749640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 1062958376529264710) (lf 1941613) (lf 1941613))) (node (node (lf 4899086345) (lf 3490139) (lf 107759119400996) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 11543347244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 105013292859412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332435) (lf 7748299118475156291592) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 13087506460) (lf 7305793452179133595690) (lf 13892706439)) (node (lf 102816619602099) (lf 98962489638964) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650899) (lf 134153237332004) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 990900778800037896) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 702640712344371216) (lf 1062957271447273532) (lf 14429642899)) (node (lf 66524279136309) (lf 16912449632) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 1062947375842844722) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 8707691942095406694412) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3178813) (lf 801731996492808228) (lf 1335435)) (node (lf 8191210140627507527822) (lf 774704904257503260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98530627489893313900199942) (lf 122610311561224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 1099000918181838922) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3211625) (lf 14764802084) (lf 9597722763)) (node (lf 24741897609229) (lf 1080958476085723180) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197967) (lf 909832138022010900) (lf 13893197967) (lf 13893197967)) (node (lf 64329148440629) (lf 1062924286098178056) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10805715085) (lf 1135006070465912884) (lf 882803388063383602) (lf 10805715085)) (node (lf 64325255864371) (lf 136351656640566) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696389844703002698) (lf 1004418176765280294) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980598971) (lf 1098953083654569992) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 117657408552976) (lf 8707755023276515573828) (lf 3959660571)) (node (lf 33539064487979) (lf 113256140750924) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 101162049855544) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 909804097522712588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 1062942977795899428) (lf 9463472261)) (node (lf 1466531) (lf 10469670940) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 860278797688422412) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 134155184103540) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 3277173) (lf 8707664934791293583398) (lf 42334217707533)) (node (lf 11142112669538808283150) (lf 9150422825756193669166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 122606686879780) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 990885385637019656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 14362894422) (lf 882806686598266936) (lf 12013723795)) (node (lf 64324987297813) (lf 13422461000) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 1004410480452206634) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 882782497342259212) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025421) (lf 981863890047156240) (lf 1062958370959196230) (lf 33537051025421)) (node (lf 33539064504365) (lf 1117024657037197388) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 6979838012) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 882786895388770324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 945857082320945188) (lf 10134560903)) (node (lf 3825524773) (lf 981870487116922908) (lf 3825524773) (lf 3825524773)) (node (lf 1663051) (lf 891789698409218060) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 7231754255613330292744) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 774704907278172292) (lf 3408255) (lf 945847188192903206) (lf 774704907278172292)) (node (lf 16174653585) (lf 837768492375031860) (lf 16174653585) (lf 16174653585)) (node (lf 1089990970954113218) (lf 111063492804644) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 8707691939896383438856) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 109956800512035) (lf 909828286778523704) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 131955220676686) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 122607492366386) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9002758782482003574796) (lf 1007735) (lf 1007735))) (node (node (lf 720662262378037388) (lf 837769590141796376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 12818645087) (lf 516151) (lf 516151)) (node (lf 8121032777) (lf 122610312052804) (lf 8121032777) (lf 8121032777)) (node (lf 3440927) (lf 7305712375291212873748) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 9002902902068126203924) (lf 286739)) (node (lf 1319055) (lf 113255335444504) (lf 1319055) (lf 1319055)) (node (lf 125907571875973) (lf 1004410478170505224) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930637) (lf 945866978798223434) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900799099506311300) (lf 3408225) (lf 108858631045156) (lf 900799099506311300)) (node (lf 129204361732267) (lf 119858310889516) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1004393986301149204) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 837764093187670060) (lf 990902980105027626) (lf 9346855575561)) (node (lf 133603213615283) (lf 1135006070466150452) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650839) (lf 860285396503117862) (lf 16577650839) (lf 16577650839)) (node (lf 17249018101) (lf 7748542312855034740744) (lf 17249018101) (lf 17249018101))) (node (node (lf 963870385950048390) (lf 7379472327789397770256) (lf 111057654333500) (lf 963870385950048390)) (node (lf 3825639449) (lf 109956800544840) (lf 3825639449) (lf 3825639449)) (node (lf 1892547) (lf 105015708975160) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 945832893065166860) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3326269) (lf 909818389160312868) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 783712102706954268) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 1062924286098661384) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 115461539561554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3309933) (lf 134148204068900) (lf 11476787339)) (node (lf 59926403964941) (lf 927836087681400876) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 1004418175557320724) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 747672308961034248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1319057) (lf 13087752250) (lf 7305793456577180106802) (lf 1319057)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 122606687420454) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 666609714691473420) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 136349106503696) (lf 9002920942854914785348) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 136347495596108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1098983324787834936) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 945832894541742092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 882803388063301668) (lf 13221601413)) (node (lf 3691372583) (lf 136349911810076) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 765688908842614796) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 129757338239080) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8707691956389057855526) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 11677630510) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 122607492284452) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 7231925392399170682888) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 1335392) (lf 1062950674377441336) (lf 14161436819)) (node (lf 134702591025301) (lf 138551887888456) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832844956) (lf 909820589593149482) (lf 14832844956) (lf 14832844956)) (node (lf 141304224653533) (lf 120955674591244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10477894764999764770828) (lf 927827290380009496) (lf 1062970471895367754) (lf 10477894764999764770828)) (node (lf 68723570860077) (lf 981897974907617358) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781927) (lf 129755190755388) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 120956211462164) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 1098979471933243428) (lf 13355835527)) (node (lf 7046897703) (lf 6862999537914772619308) (lf 7046897703) (lf 7046897703)) (node (lf 58829979623499) (lf 945832893937762316) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 990868892962357256) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 9663963152) (lf 1098969576328986662) (lf 1140973575)) (node (lf 131953073684624) (lf 12080283700) (lf 131953073684624) (lf 131953073684624)) (node (lf 8929206034056095482002) (lf 115455096930340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 909801896486076424) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 10939531340) (lf 8707809059874974351416) (lf 99516339626117)) (node (lf 100617327796375) (lf 786516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 891817741525762098) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 909407) (lf 7305676342096147333132) (lf 909407) (lf 909407))) (node (node (lf 990878240020267148) (lf 622616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564847) (lf 1004384089891045384) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 828743699323617300) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 945837292588253204) (lf 1204357)) (node (lf 1269903) (lf 119852807913496) (lf 1269903) (lf 1269903)) (node (lf 1026930679425286276) (lf 909832137216704520) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630956) (lf 111057654333503) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 3514795) (lf 120959835652132) (lf 1138699)) (node (lf 129204361715851) (lf 138550008840236) (lf 129204361715851) (lf 129204361715851)) (node (lf 1495254455082893324) (lf 1004400583371014164) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16577880243) (lf 828737101985251336) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 927848737165393964) (lf 120957688414250) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 837769591886659638) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16644751560) (lf 105014501015590) (lf 16644751560) (lf 16644751560)) (node (lf 1153058410315284664) (lf 9002920909869565952008) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84626873552489231146975240) (lf 98965710602256) (lf 14764802108) (lf 84626873552489231146975240)) (node (lf 136901614297269) (lf 109957605916744) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925283) (lf 1004410481391730744) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 7305793435686459179020) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 1098969576328445988) (lf 2483101701)) (node (lf 10805813393) (lf 8855247889082935050268) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 1098953083654496264) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135037413930598572) (lf 1062964968028889170) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624500363) (lf 3408241) (lf 7231889380094826070054) (lf 13624500363)) (node (lf 59927477723149) (lf 981879283209945132) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174932113) (lf 81370840555540) (lf 16174932113) (lf 16174932113)) (node (lf 112434676557187077582389300) (lf 747672311913824264) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422724115) (lf 1335372) (lf 882803390479368242) (lf 3422724115)) (node (lf 33538930286613) (lf 12483035194) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 1098983323579875366) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 666609717644263436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 79170474967056) (lf 1062970471492714564) (lf 12550627475)) (node (lf 138001260109995) (lf 1080981565829988428) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 108858027065404) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 1062926485121990668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 120958224842788) (lf 1543577607)) (node (lf 127005875364007) (lf 85767544733724) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 828739303625916428) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 1099008064269221996) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 3375485) (lf 1062940778772791334) (lf 86321394720907)) (node (lf 16040452263) (lf 131953073193006) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 12818284580) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135041812513980596) (lf 9002812823478508863496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190509587) (lf 16107724912) (lf 7748515317645549535288) (lf 46731190509587)) (node (lf 134152768102548) (lf 14630469708) (lf 134152768102548) (lf 134152768102548)) (node (lf 16913244316) (lf 105014769811498) (lf 16913244316) (lf 16913244316)) (node (lf 1153060609606975708) (lf 6272640659568023879692) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478020867438799912972) (lf 11543085080) (lf 120960372768850) (lf 10478020867438799912972)) (node (lf 68723570810909) (lf 138546787385428) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584161895) (lf 1004411581708681284) (lf 7584161895) (lf 7584161895)) (node (lf 3408153) (lf 7231871355800711905300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 14764441636) (lf 7305658333200028598407)) (node (lf 7046733833) (lf 8043591158634331406380) (lf 7046733833) (lf 7046733833)) (node (lf 99739700883462732043010058) (lf 122610311593996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974509) (lf 666607514057605128) (lf 1974509) (lf 1974509))) (node (node (lf 5301985295) (lf 107212852920344) (lf 7231952432688632627242) (lf 5301985295)) (node (lf 63225610018867) (lf 131953475846196) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 14967078948) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1062924286098374664) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966046916740) (lf 702640708586242064) (lf 1098999267706437688) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 14362083414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 1004413779524010034) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 6789203536828359393292) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 14630469656) (lf 270351) (lf 270351)) (node (lf 680003) (lf 860278797419986952) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 909835982755938374) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 828743702276407316) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1098999265290518548) (lf 1204359)) (node (lf 1564823) (lf 1135026961187029016) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 945830694914506760) (lf 56630687899719) (lf 56630687899719)) (node (lf 110016824881924623227781164) (lf 1062960575552520266) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5033271307) (lf 3228003) (lf 120960372588580) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 94563637755948) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339945998) (lf 882786897200971796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 909801896485879816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187983) (lf 13087653934) (lf 828760191998033970) (lf 1187983)) (node (lf 1482805) (lf 12214501430) (lf 1482805) (lf 1482805)) (node (lf 16644751560) (lf 1004411579695415334) (lf 16644751560) (lf 16644751560)) (node (lf 8255135803) (lf 120955406712840) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 109960827043856) (lf 134148204068924) (lf 10330428900450345598984)) (node (lf 136351858475188) (lf 1135017065582428232) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 1004413779926663224) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 9002893890470824935436) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 891806189405683748) (lf 4630618117)) (node (lf 352291) (lf 102265050841116) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 1004384090159480844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211047) (lf 14764802143) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143932939) (lf 3506545) (lf 9002776811174164250662) (lf 42333143932939)) (node (lf 130303739125901) (lf 98967723868206) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955221397648) (lf 1062972117538930708) (lf 131955221397648) (lf 131955221397648)) (node (lf 112434676557187076642734132) (lf 765686707470549000) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10134659219) (lf 13826023502) (lf 945853785262669874) (lf 10134659219)) (node (lf 64325255864341) (lf 102261024456762) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 860288695306485802) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619388) (lf 765688905285795852) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698373275) (lf 927820694518611984) (lf 9003074065242245660740) (lf 14698373275)) (node (lf 1126004372998078634) (lf 1135026961187029068) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449944167) (lf 115455096930364) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 765693303332306964) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 101159096746020) (lf 4764852231)) (node (lf 1035927981531652258) (lf 927827291588378652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646789) (lf 122604942229516) (lf 1646789) (lf 1646789)) (node (lf 70926084186217) (lf 6124949611188743929864) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95118293049477) (lf 3506557) (lf 9002893904764476096550) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1080959575597350958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 122608700391460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 7453313342881852227592) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 16644595832) (lf 9002893914660080746552) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 16912449612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1098983323848310826) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 7231871351402665394188) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 12080021528) (lf 1098993765584797778) (lf 88521223348365)) (node (lf 95509714816837451367415836) (lf 122605479125012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584161893) (lf 945863680263340100) (lf 7584161893) (lf 7584161893)) (node (lf 3391773) (lf 9002758786880050085908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 891820483057057828) (lf 40133852209159)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1062954524816015372) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 6789068426640514777096) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 1597464) (lf 9002839863767970807850) (lf 13892722831)) (node (lf 63225878437907) (lf 981883680853688372) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 129749620351012) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 990899679288393736) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 79169937670160) (lf 891820483057057852) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 122610311905330) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 7453313345080875483148) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 16912449560) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 860288693024784392) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 120959567388742) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1062930883168141332) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3506479) (lf 882786897804951572) (lf 286725)) (node (lf 86441664369572614215221262) (lf 119852807847960) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681079912863791333380) (lf 122604673794056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 1062958370959122502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 4899151881) (lf 3539291) (lf 1062957271447273508) (lf 4899151881)) (node (lf 90068884532266470469812234) (lf 113261241024556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 81370236092436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 990873291008933896) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 107212853313564) (lf 882798992432857130) (lf 13892968591)) (node (lf 100617462112403) (lf 1080962874132299828) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134423) (lf 134148203995172) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 891787499989942280) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 702640713149677584) (lf 108858631045180) (lf 12282159239)) (node (lf 3825655833) (lf 136355548954736) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 1062972119552196658) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 9002839847275296391180) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3244349) (lf 828753594659684388) (lf 1597579)) (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 105012488110088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 120960373481554) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 3178861) (lf 129757136912420) (lf 10403029131)) (node (lf 59926403964965) (lf 1116987273641558060) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 909808494965243924) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 1098953083654012936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187981) (lf 12215148598) (lf 120958224924722) (lf 1187981)) (node (lf 33538661834789) (lf 138550679928886) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765570287405265141786) (lf 122610311807014) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846315739) (lf 9003074032256896827400) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 119856431841296) (lf 9002902928456405270596) (lf 6107144219)) (node (lf 33539064487963) (lf 117653516222540) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852630117) (lf 122607895380024) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 8707773006888699510796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 1098971775351734308) (lf 10000343173)) (node (lf 3557138469) (lf 119857237147676) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 747674510333100044) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 134155385667700) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217674757) (lf 3309941) (lf 9002812839971183280166) (lf 42334217674757)) (node (lf 11142328850567594852390) (lf 109962840309806) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618231379) (lf 105014769303588) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 765686710423339016) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 14631067738) (lf 945857082320977976) (lf 14161207443)) (node (lf 101716973740181) (lf 13422559304) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 891817740988891178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 891789696731217932) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 1134986279256850448) (lf 1098987168515031110) (lf 18143888187405)) (node (lf 33539064504349) (lf 1135043453861691468) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 12818645052) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 891794094777729044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 120958627545124) (lf 11208302727)) (node (lf 2617548809) (lf 6641611587432091074604) (lf 2617548809) (lf 2617548809)) (node (lf 50033081294923) (lf 1004411577950584844) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 7305541231908302716936) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 774704907479523460) (lf 3506559) (lf 9002956955159259398182) (lf 774704907479523460)) (node (lf 11678351504) (lf 109963242962996) (lf 11678351504) (lf 11678351504)) (node (lf 981902380672499858) (lf 111057050353700) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 9002839845076273135624) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 5637767203) (lf 8707773031077955321912) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 136353267253326) (lf 101717107859607) (lf 101717107859607)) (node (lf 193522637217886) (lf 882810542271004722) (lf 193522637217886) (lf 193522637217886)) (node (lf 1007727) (lf 6789167508031340363788) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 12214255640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 630578720997998600) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 107764958167108) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 7453286327881157722132) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 909808495569223700) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 963883575726948376) (lf 1564833) (lf 1564833)) (node (lf 125357748953282) (lf 891817738707189768) (lf 125357748953282) (lf 125357748953282)) (node (lf 68727060930605) (lf 1004418179181199434) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 3440993) (lf 1062958370958917668) (lf 109960357789828)) (node (lf 102815948431499) (lf 11543511084) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710733) (lf 860280997248581652) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 747672307484622856) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 11544059948) (lf 8707773023381373927466) (lf 18143082815497)) (node (lf 102816619585683) (lf 9298239976024551850036) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1004400584578973734) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 990902977823326216) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 774698305845559312) (lf 1062960569982206012) (lf 13745439023113)) (node (lf 8120639541) (lf 109957605851208) (lf 8120639541) (lf 8120639541)) (node (lf 1892515) (lf 122607895019576) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 120955674787852) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3350935) (lf 120957419438116) (lf 1089541)) (node (lf 2214797329) (lf 98966515908636) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 1062972116733624328) (lf 127007486189767) (lf 127007486189767)) (node (lf 9298240007368016167084) (lf 115455701016658) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 3342701) (lf 1099008059235991588) (lf 13624270987)) (node (lf 33538124849165) (lf 981879282807242796) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 120956211945492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 7231871349203642138632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 13423108168) (lf 7453367409167124955186) (lf 1204243)) (node (lf 64324987412517) (lf 12482871354) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 1062954526560845862) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 7231790286609372577804) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 138548129792016) (lf 990907379896434756) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 138546787287116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 1099000916973879352) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 9002956940865608237068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 891810587452260388) (lf 13221666949)) (node (lf 30239724199943) (lf 138548935098396) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477237857281687560) (lf 860285394758287372) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943791) (lf 134153237332072) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 882796790993616934) (lf 81000834017453136398098442)) (node (lf 11745452175) (lf 117659421818926) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 105015708942372) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298276040563618513076) (lf 7453286321284087955464) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 786499) (lf 1098979471933276216) (lf 7748434236364146507923)) (node (lf 101167217918100) (lf 13825065036) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553297944732) (lf 945860936517435434) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527069) (lf 76972793561100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478020867438799962132) (lf 981870486713761816) (lf 1062960569982451786) (lf 10478020867438799962132)) (node (lf 68723570860061) (lf 117654187327572) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 129749620613180) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 81370840072212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 108856349261860) (lf 11208417415)) (node (lf 7046750217) (lf 98967589650476) (lf 7046750217) (lf 7046750217)) (node (lf 50032947060747) (lf 1004418175020449804) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974511) (lf 630578721601978376) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 10939924496) (lf 7231925411090868355114) (lf 3154255887)) (node (lf 16107552912) (lf 117659824472116) (lf 16107552912) (lf 16107552912)) (node (lf 64327135158341) (lf 122609640030244) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 945830694041911304) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 113256140750883) (lf 9002956965054864048184) (lf 810733704834072708)) (node (lf 135801968418983) (lf 16107044948) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 1004411580500721714) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 990885385905455116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489035404) (lf 13825064984) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 565315) (lf 105012487553032) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 7231952420594004721684) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8707809040083765051412) (lf 1335429)) (node (lf 1564827) (lf 6443139096) (lf 1564827) (lf 1564827)) (node (lf 125357547602052) (lf 909801897895477256) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016382146554406048989228) (lf 111063493050442) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739467) (lf 3539297) (lf 111057654333476) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 900814488574951468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495254455082844172) (lf 1004403881905946644) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16846315731) (lf 74770817515528) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 963877534184423468) (lf 1062970469747884074) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1753288) (lf 122606687060006) (lf 1753288) (lf 1753288)) (node (lf 2056315) (lf 990907375869902856) (lf 2056315) (lf 2056315))) (node (node (lf 10330320810210796666888) (lf 7379508356586416799760) (lf 129757136912444) (lf 10330320810210796666888)) (node (lf 12416630964) (lf 8043744296414825070664) (lf 12416630964) (lf 12416630964)) (node (lf 1990851) (lf 891813887665029176) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 7748515293456293724172) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 828755793682972708) (lf 4630585349)) (node (lf 10805805200) (lf 6863008536317934354460) (lf 10805805200) (lf 10805805200)) (node (lf 127007486173319) (lf 1099000913752653832) (lf 127007486173319) (lf 127007486173319)) (node (lf 1135039063399366828) (lf 1062972121699680338) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7748398214159633039398) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 1080958476085887020) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16174882961) (lf 122605479460884) (lf 16174882961) (lf 16174882961)) (node (lf 112434676557187077582258228) (lf 8707610875103090622472) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5570207763) (lf 622659) (lf 9002902918560800620594) (lf 5570207763)) (node (lf 64325524332597) (lf 131953878499386) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 1099000915765919782) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889492541) (lf 8707529812508821061644) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698111123) (lf 963849490866470928) (lf 1098999268511744068) (lf 14698111123)) (node (lf 138001260109979) (lf 1135024762163740748) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 122608834625596) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 1098955282677825548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 97863514603556) (lf 2617319431)) (node (lf 127005338427527) (lf 963856087936237596) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646791) (lf 1004403881369075724) (lf 1646791) (lf 1646791)) (node (lf 8855513644349823500462) (lf 1099008066416705644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 3391869) (lf 7748515307749944885286) (lf 95118293049483)) (node (lf 16040452239) (lf 136351119769646) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222141603906) (lf 14965768228) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982748852) (lf 828737102253850632) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29139004497941) (lf 16643981347) (lf 990899682509619256) (lf 29139004497941)) (node (lf 1499191) (lf 786508) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1062954526829281322) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 6567788564747913576460) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86322065875085) (lf 900814488306286616) (lf 1062970472432238674) (lf 86322065875085)) (node (lf 68723570745373) (lf 981902372954128470) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500755017) (lf 909834889686761540) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 7748380189865518874644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424597) (lf 6979813412) (lf 1122313)) (node (lf 7046897673) (lf 8855247897879028072492) (lf 7046897673) (lf 7046897673)) (node (lf 99740291179273090748661770) (lf 105012756545548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 6124985639985762959368) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 286744) (lf 7748461266753439596586) (lf 9731956875)) (node (lf 63225878454323) (lf 136351522422836) (lf 63225878454323) (lf 63225878454323)) (node (lf 1531270608053633044) (lf 12818645028) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 1098953083654209544) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 774698303697911824) (lf 1062950674377801784) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 945860937054306354) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 8707664920497642422284) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 786456) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 1004393985495842824) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1004413780866187334) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 9002839851673342902292) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1062930883168501780) (lf 1335431)) (node (lf 1826967) (lf 138546787385368) (lf 1826967) (lf 1826967)) (node (lf 47833655336967) (lf 1004418174752014344) (lf 47833655336967) (lf 47833655336967)) (node (lf 139104396091627) (lf 1062960569982378058) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 3260771) (lf 115455700910116) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 963864884029259820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 1004410478975811604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 945830694041714696) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 12080021539) (lf 7231952437086679138354) (lf 9731940489)) (node (lf 33538930286643) (lf 117659958689846) (lf 33538930286643) (lf 33538930286643)) (node (lf 2031816) (lf 909832139229970470) (lf 2031816) (lf 2031816)) (node (lf 16980599027) (lf 1062970467466182664) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 9664299024) (lf 1099008059235991612) (lf 10330428900450345582600)) (node (lf 16644513974) (lf 113255335444556) (lf 16644513974) (lf 16644513974)) (node (lf 7315726437) (lf 945860937456959544) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 891789699013197836) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 945849385739436068) (lf 2483200005)) (node (lf 417827) (lf 109961632350236) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 105012755988492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 14967079016) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626565) (lf 3539313) (lf 7231925408891845099558) (lf 42332338626565)) (node (lf 15906218125) (lf 100067235512366) (lf 15906218125) (lf 15906218125)) (node (lf 16107815056) (lf 1098983322371915796) (lf 16107815056) (lf 16107815056)) (node (lf 139104933028083) (lf 7231889363602151653384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 688163) (lf 120958225285170) (lf 10403094675)) (node (lf 33538661720085) (lf 927843784262795322) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 122606955495466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553852) (lf 801717702841630732) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8043618171440365453450) (lf 79171280338960) (lf 909835983359918150) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 131948912312396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986815079) (lf 122609640030268) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 801722100888141844) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 882806686598234148) (lf 4764917767)) (node (lf 1035923583015338118) (lf 85768350105628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 882810539720867852) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132323242088) (lf 6272523563778688778248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 3539325) (lf 7748542329347709157414) (lf 702640716170477700)) (node (lf 11745468561) (lf 6863008549512073887796) (lf 11745468561) (lf 11745468561)) (node (lf 102158438020456222074355730) (lf 108864469516324) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 7748461248061741924360) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 16912769148) (lf 891813888269008952) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 13825114190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 1099000916034355242) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 7453232280287582666764) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 900818886352863256) (lf 129757136912488) (lf 121506840682645)) (node (lf 11658900734476825231388) (lf 105014501302310) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 66528037642313) (lf 1004418178778546244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 6789203541226405904404) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1140924421) (lf 3359067) (lf 909834881834975268) (lf 1140924421)) (node (lf 32438747504683) (lf 7896026213243641315372) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 1062926485121916940) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 666607515668217864) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 10469269532) (lf 120957688053802) (lf 11745222795)) (node (lf 92484965266054652776169490) (lf 1080962874132234292) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248672278) (lf 129755190755364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 882780300735184904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 6715317483540607893520) (lf 909834881834975292) (lf 5838675991)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 105015306682418) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 7748461250260765179916) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 109956263641112) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 828737104602660872) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 122610312069190) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 1098959680723976212) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p37734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc639185490ea94cbe4f58387162d13a61fe84e89faf4cbc7eb84f521ad4cbe27984ef1fa94cb60d281cea35f13cc8d7532b89ea13cc8d85329837603dc11253278f324c9698c822d112e073c3f0c8310fc14c8e0d5871d098e14a2990c725077915be2ac856e882b012420a531f8ac6145298ec6470c8a166a98dc88f119b233c46653198ab208b42b5531787260e244f3531581b607b2989cef11d0e072c736531180ce4c3e0238088a3b30b3414c4fa9891612447d451b7a03a46dc27891d8a61b0fbc0208165259e1022274c69b09d12c9659289faa61706bc06b81e4a1cf1e7c31487529fbb3f7487384f121b938ee6608e3b09e237ca274c14d09d10efe1f483bea61317b404d857d050a228c3ffc82f0ffd2c961c38b24a60f050c2755305a5ee4bea981c04702e24c0600e8088a5ff158c28c52fd83720f0297dc06704c14be62b0856309c94bde2e685c90f190c0611f8300a5eb0ff40a184e8a5e71c941df52878f3e4a1a978c3fd09d148c6023808e900748c440152ef81de0b2a1e0c3e907814bb61f4872507814bae0d881eaa5d3180405a829ca5cf4b7c7d152e5847a026c14052e38ca6193c2cd440587de10127d1c23d01360a1a528c9b114a2030454b4f999f463e642458fb2a5c311342d18408a5bf48b43db52dd870a4b74570838b15ed4b761c289dca5b71e4c39e521d87e617bc90e92d4a5b312348da52d7807a4b4a96ac23d01460a1a969c5a9081520ee444883a8f9f22243e752d187261ae2967c83d0fa320bc3e84f219e2e3c842778efca59b3c5c2798f20a59716242c58730a59316042c187308daf173c36b52c782be073a89cc7810efa1dec12a837d04360b72886d139074a4432962c8d711b222d2961c5590f3615b23adc0db01ae1d6c035802ca4f7169c01a927aa583169c39c861aa57f16ac2f6823d013649ac142922d0fd54af6073879d0f194aee1fc85650ac6110a95cc2dd015e041c24252b781460a12405c8d310154ad695a860f0c222f0a95acaa30c1a2ae2959d2b30b5e16ac8de52b3a10e169c84452b18b361afc31652af829a13b21aec3e506b94ab601b8406a55702ac24152a9836606bc24152a78ac618dc01681ad04494a964718802a54715642b681cd2543223494fc8d90fb94a76333923110bd039e390871f0b35038e071801301cd097e120825ea53702ac24246d784821b5a94cc5fd090a120401287270b354a5e39185490ead4a560d3852aa527190433352918c820934165528f8156121a946c5490eb1224e44a8892a5171c740d583aca5130fa439692878c8a1e32942c56107d21cbc3c64413809e104a941c69b029a0c5a0f7c68b0b361b9c36941ed83da08240f7526d8afa49b430d5281866213d409a8166a4ff0e1c58c527d8b8a0184214527b847249e61a082b1049149de0e085210e66154a93ac7250f1949ce45487eca4e307040b7526f8f4e20ca936c8a711a62262935c23900760acc12452698bd6185a92fc04524bd499e11c834105460922932c7390ae5498e0958088a4c30484044525f8242038292ec4070c36496e41b88a9919622a292cc34124af1ce435d5249808a49223d7c7af118a1aea92ac6f503160de2929c12b011949462f18616909b21344698832a49f006c009808ca49b213446987eaa497006c00992498242022a923c1e302e149162d6804109ea102a921c6990e5e0c62920c4f3026e059a91fc5af068a092291ec1670fde1f3645887cca477213446987b6a4730134209461d82fe1b7c0ce870302f31f6c44a88d082e71c8c2a1409382f200540b9409181260044048461987f648e22b9c61d0ae6186291cc601016a121291bc59b0cae1a343c6523581520b3414d5233827e04f411252198aca195425751eb855641023adc1d703ba035c112813d23d51d663ac87710eb547ae12080df005a075c0ee91eaa40709141a59202908f2224423441187ee10423fbd2190fed48c647188b2907f234c42647a78f4e20fa917c14102e9217645d885ca45b234c3fb522b804605da20bc5b5082d48a6420884e882311742084007800e000c2f6828490df1ebc43748a58b82109a3d5c7ab1149489e0a18170a44b008c0b8480f8f5e203a420c7ab1081488e1fb8410a4430fdc20a521f87ee105a90ec4770f661ff290dc61b109a486646988a6a42f186c30b92158f26199a42ac3f70b6e105a3d9c7b310a9484e40687f991961fe2908c2310ab202042b6920f8232483644887c591761f1231bc185031200b2319c6370b0218ca905c187030600b2904c7230366150a903c0ef022d481630980c509291b5e03982608407080c0fd871b075e1cfc40e88e311a91b4636b85830da10e169028391070a279a902cb25070627ea901c1410d220c5a900c20b042607aa8ffd157091a458a8fec1af0366121a8a9d1fd22ce12448a951fd891e12348ad517f892245fa8fdc7790eee07640ef8224a3f3083410a81eaa3eb45d41a09066a3e709042c5831104c547c68f991f123ea41ec190912aa3ef1de43b8828f078147ce8f98337063e0ccc82d51f5864a0cec82551f1a3e247ce8f9832b068241228f9d06d064e448a8f8d05d223a0cbc8a751ef8ef21ddc8f6c06b23d701bc11251e9809a105a8f3c04b02ed47968f291e7006200d479451e7a3ca39d401d8e58a3cb00cc01c803f1cb5) (ReplayFast.packedGroup 6 0x9bc08b53b5834a0ebe38d83aea76717dc14c53b18106045a9d7c7bd0fcd4eb69b28664a75708cc04193a98ade4d440ce53a7809a488a9d2c7d70f854e8e3f9883ca74348342b7539fa54a1efa9cec71d08ce14aa9cdc28d0c054e66905837aa72f03d424f53958e5e151a9bcc22d01824d649bc889103f61f1408a4501830214029bbc63f26ed4e4e02580de91bf1f8446f47df83a21f7c08a5391835614aa9c7c06704bd4e362da840ea71705fc0ce5389836615129c3c63f09394e162e78440a7071c6429553818b560acc93592730c354de61169378a6f71e4c9bd935891ab1c6c39f820311aa4dfe95282c8a6fb06f439785448cd305640e746638cd21d84331537b911a224445888b90e7e1d9c3325379a6b24a840e8537781e212729bac7c5022d4dce0d281d0a6e30744950856ea6df1c8c2a2444f8836113a9b6d2e101194dae0d3871926d3131c29453678c7e199a9b2c56f26c7224c45e5361825602429afc5e325254d7632182ca8f93045c3e486668fbf1f143ef534990de20e2994c56f26471cfc98bc8b111194c26449856ea60b1ffc3f352ef82fe0662907c233018a483c2b752e180c6019411252d98f621f9296bd20f26b122fe08a86650f931f2445f52d38036022295fc0f1022d4ae63ca856ea56f39d42798ea6a56322e433252ad9046225a951c14d0d360c623adc04b0eb50b6e1f682daa53308f498452958b664ac292ec3ef24b94a1e1209304a50308b4951526787f64ae22b5c7990ad549662d79258a47f0fa49a452358ac24ca290ec55b2645476624792d8964b124496b48e9806e4b82473c721250d2396051921c91c709048ec48e187ce4bba46cd3171649235e1f792d291a70acc95f48cf87de4ab2465c5ef256d23162ad9294914b0fc445248bb807e48fa44ac5af24cd22261fd9298910b01049404831848648d217fc23f05fd0b261f382c8850708f41414287847a0a1a142c23d050911ee1f9847a88470fc4211442987e210a21afc3e506bd0b2e1f382ca858b0f9c162447787e611da1adc3e506b50b1e1f382c6850308f4140424984720922181c23f0605101e1f7840688170fbc20544db87ea136a212c3f10849109e1f8842688570fc421544d787ea135a26fc3f509bd13661fa84d88a4f156c293452b8ab614aa24ec55f093914962ad85248fc720c43f148239062208a40dc8311035202641888088f9320c43e44207912a081a433c89510cd20be44a88848f8f22543e347db912a1f6a007c82f001d20b6417882c8fe720bc3f947bd905e1ef2409c82f10251ec644487b08f7722243dd4871911221c245cc8bb1171219645d886490ef233c43b487d919e21f2425c8cf109522c646c88d691032364440487591b221d242dc8d910b5207e46c881e90032364400489d91c622723dac8e30f6921fe471887e90f3238c43c485f91c6217a40ec8e3103920564718814914722c44624829916220a2428c8cb10a1209e46588268f73232c3dc47e991a61fa23d2c8d30f4921a646988688edf23a43b748a191ca1dba44fc8e70edd2276470876e8afb227c2be489b913a15f244cc89b0af91fa644c857c8fcf228c2be47e5914215f2103c7e7040d1f8e3f482068fbb1f9410347b58fc6081a007c7b5001d1ec63d8800e8f5b1eb400747a98f52003a3d2c7a5001d15b611685590ada223446c87dd034a073c46b871b0e7a222c471881d06620eb293cc2390b4e49e29adc04f243d0ec61f183b0875b0f8c1d643af87c60eba294c55b0a5113fe2ae84fe8a031574280449f8abe127a23ac3f308e911e61f9847888e70fcc23944dd87ea13722b3c5590acd15a62ac8568a67f090c99f441787ee105a99bc561266d4c861f49320882b0fdc20a41738ac205ca97dc24125f547a61fb91e8a5e70fa4979530787fa4c1a9acc23325854b562f792d4a5530fec95452ab87f64aaa957c69b255d4a3e1fd928ea48b0fbc922526b8b5649aa921c24524854a2e1f1928aa5370fec94d527d87e249f2209c3f7082548e61fb9238a41315249045357809e104216ec3ed05b912be2b284ae852f090c14b429b84860a6a14cc243053114fe2b0853e881f0fdc207448987f61222241c3fb090512061fd848086ef0fac1bb437b87d60dea1bec3eb06f913961fe84e487870fa41e143bd87d20ef21ddc3e907750986120826084bb090412e42638482098a14ec24305390c4e1228312862f091418b44ed87fa13b2273c3fd09cd096e120825a88830fe422045118ac614421bac3eb06e90de61f583788637091418d4315848a0c5218cc24506310a7e121829e88870fe4221443f87f210fa21dc3f9087510f61fc843c890b0fec242448787f6121a275c3fd09d5151e2b085468a8715842a145418ac215022a2c5610a8947f61fd91fca66b0fe499a52f987fa4be2974c24325d14a0e1229282a4ab0fac92a4855809e21529aac047260205ba9a9c19926a3223c3ebc8cf0fad4d3e2988224a69b0104204534b82ce4b3e96784088feb233c3fa4817919e205a9a4c28907754d1e0d881e4a68b1ae49a1c409268320ec4634fdd826a4c327ebcfd71fb94cfe16780ad05354cf63e788c6a677173438a53398c3e18942cd5337837605ca16dc78d05b6089299ac0730b9e110a999c2450e4a1c7c18d4103820603fc016440987de10228fbc1b923ed)) (q (ReplayFast.packedGroup 6 0x1a24a5b8cea85f717b41f7823f07d20fac24580a3080e20cc3f487a505fa0bec58954bb824e0bbaa5bc3eb07da12446788c3f0a5a02ac2758487003a162413154af87d20fb4a56c601016a0a7a68fc3a907d60fb468f857f04b9528e2f687e8a9031f3c0b3547f87d62362a3bc5890909347e68f83a89a6b21bc4224d2f8abe03d410347a990821ea2694c4990216196425e4d238d121fa268fc3eb07da487c008825a9a2b0fac1f685cf00e6098a688c5890036098a686c5f5251d342e0458cc38036037a622c2a105cd0bb61f68675057e049c1764bf5857e03925efc6f70a3d240e363851e902b1704211476f8a5a4a3a39bc45d081d16fe04e80d08b7b140c28b43a99a2a528c40a815107d2083c10b8bf51a1a344462281e50396288451e83a51a160aec5fa8d0d102a054410782171a2207941f48c45039628f41d283a907d628e417c8cc31a521694a3b831d294600fc12487ef10520f7c48183ed14521fac11c8bdf07c234bc68f87370fd216f42df876e9a232fd468694a32902348c1d28d109a472054a3b8cc31a52169418e94a3007e09243f7882907d20f64599815913d1344615c8d0a991716dc8f44bf597ea34d46618d2928ee0d246884bf5998634a42d29477063a528c40a803f04921fbc45187f10f9e05441f4869f295e0d4ca5a8d23248213cc0e586bb24b231141e78d2f057e2a0240ad477191652ec1a683eb1a5252dc69a94af068e343468a837f2946330c2d2831d07d209d45fa94bf1a160e9458894ad13d20afc0be8c45033600ec3e98249102a1fbc1af88a310521d7c35c83d927b22cd25facd29198609d4a3f8bf4a97f52bc6619477063a0ae415d8c451a5e49ac39c94bd8fde228c35a54b787d652daa5dccc31a5234461398d10a947528c68a54b98d1e1b32a57c67f295e3432a5bc6f7073d52d61f483eb2967053434d831aa96317d431654af87d20fac33c867d063605346914d1f8bda347c68554ad9a5e34543c083e90ef234d43a98739167552ae4548614a953525406654a78006001414392130605528e66182a105620a8ca514809970e0e2c591476f858e20243b7548187d22a04a459480a94b047c173548b87d20fb4a4554a39a5e342ca50c3e907da4eca968c67f026a5284180881110161f3c46092d102c952861c3838902ca4cf435c549f964e0e1c4fe549d8d220c52a4dc09b01a1347e1f483ed0bd217ac14f80b51a3d526639986d4a92f0e942f68fa2a92b1ee43f6549387d65246388839aa91f078c8f3548d8d1e1d3c36a548b81520a5aa44c44b0b82016421454878a064bd2a42c5b7082b118420a548384921ae445187eea8ef330c1f58d2904e651daa40c3a51a1551e6a3c8398a8ff0fb409582e6a8fb1a3c983547b87d60e5aa3cc77907d61e1c1cb8714a8ef0e5c688547587d60fb4033825aa8e71904332547187c61c6c44e53c58d324f12a37c71b0e7d51b62db9238a79303d49e4546b846251a60cc87d7111e15baa33c1bd0e5e150aa32c0f701f200b2a31c1a528c31c6c1d6545f84664fdaa2ec2330add516e371818106bd22860bf86df09fd207e40f88a0a8b31fcc3f3545785e61a7c1a954558b621022a29c88f1122233445c87030ed6197aa26d20b005a0c1c1bc52b58c7e199255bd44d256a2adaa28c22d034e4dc2a27c38b02fa1b841af544da56a2f643098bbea6cf17849b3544b8c1e1d02a24c18b0a21511e38c9328a88b08c40ce51d98dbe1bfa53fc17d02fe29fa8e6c1ad03c93e667cc91d9235212448e641478296051c112544383d64bac0d7829ca883117ca024b2982fa05fc59453a98f3208c49d4543f87d206c411253e783620f028f9d1f327cd50f69a086b2a8330604a0c543b863a50748f85439815217dc14d53918e3a4e42a1bc1b125e550d634886d2a56318343c9822d25724ac499448bf84561e4c06188bea86708ac3cd93d0a8634ae4a17d20d022950b60d893eea8570a241e054298466509e9d08116a84b020c0ce5423845a4ae2a10c77b0dde1bd497a8542a83f011c045486590ca2242a0ec1410625206e40d876e91ab09fc46a53298f2a4ca2a0dc3fd07f61502a0cc6e306b9505e3ee819ca82b06dc11247dd8fae1f729bdc60f26f54ac6448876725614f0624f849d0b824f0423c52178f6e1eec3f488ad0c7a485c2df889ca8270334a08c7bd107920d63d887fc8f571eac41a540f8f021d5aa06c04d082d4f1e1f493c6a817011c970802ca813011ca03d2e101114c5e98b856ea80b012491153d9845a05649ec9318a80706f41df54018b02164436953f1851e4fc29ffc15903994ff6440888ca7f708bc9fcc081022d4fde0788114a7eb4e8c20448bf8c1a22fa9f9c879111615ba9f8c30f00594fbe14492ec875f06941d753ed8c824a444018664a7d706b49f4c1af00590ebe1e783aea7cf0db418b53e5844a0db416e53e384960dea9f0c88110c14f7e2f180850f914f760d892eca7b715bc9ecd351033d4f5e3b9877b0ead4f5630d93d38f7a22ba9e8d3b726b14f3e3928756a79b050c0ba46ed8dda1e329e5c4672793190c24e53c78e520efc9e2c6950f190b2632182c8a78747f425753c18f661f929dfc03d01a14ef62ff829e8e5b1cb41e048bf81de190445f53bb81de04529dcc25306f61e0c16e53b7912222e43e2888b254a03bc320929311c2) (q (ReplayFast.packedGroup 6 0x53a417e8c769b5b0fa41f5869106920c5217ec2f504ce0bf21f0d4e91bcd028633e84f3026e0fd417a823b07c21fac3f887ef10d21f3c45184db09ba49040b286b90d761b7c0bf8719034e08a43c887030c3a234402b882f040e1e94050852a9b3f099417a4c53a98e37c41a48c529b2313cc33e9256919353a417a83e907d650741a388c918a709946c848c987d60fa4a0e8347063a0bd41f680431b3e23243f9824904ca53ac15094a518a5367e1f583e9283a0d1c17a8d9f04ca314a6cfc3eb07d250741a394cb0282480ca5a82f31c4e367c6d686f707d653b446c8d8ca9db19e418e86bb0e66496472494c38b061644a764dad85ea09946d64e4587d20fb4a614d9f85ea09946cf4e278096391402584ef248e389aa76c2bf0c6939169238e449b3f0fac1f4941d068e0c74a65867905e636b46cf86b8a9d70bd4132826717f9367e1f583e9283a0d1ca5a82f31b5a13bc6cf54e984d20bd2a73c0690115539615c948aa9c71964a70c12108c6130aa6fc0150046537609380dea9b70fa41f685f72985536632c812729af0fb417754d5a4e6185aa69c5ed0bd63554a578e16a94f0e94a5354cf989652bc6344e3987d60e7a691c6f71a45380634792f09b5b0fac6d692031ac1347e2c8829e9a2b04dc1f483eb296a0c6c3488e389a2304d409b8ccb296a33aa613c8470fc930861c58a7c9813162431a4b1387d20fac1f683a98532344414b42f59a3e0bd417dc2fb0b4a168c66c42fb9bce16c467b42f59a3e0ea417a8c0918420beca3a8d151c02379c613844900b2010c1f583ed04b60974a62801b0b1216ec6bf8b13298319d41744b1387d20fb414f8d55054209246e387eb074a48b43d392d5084e385c24c848485f70ea468f8c21299e0bec5894bf98b1218b2589c27304ea51d45fe42fb8752347c17d947504ea1c4461942fba8ea0bec02183ef04720fa41f583ed04ea096c12e9475298a530400d858917f60a7c33f8bf929a61fac3d387e90bde2c4aa69c3e907da0a7c5fc8895180953461aa94cb06a1533e1d48d1f18420fac139827528ea0e7c5fe54cd8b661b342c8862ca9970fa41f594bf82820c6a0bcc1790331308666c8c211a4552de2d9874f0d99348e1f588d9073e333a610cd1519be33dc1f583ed184251d45f7825b04ba5314008801b003a16242c58d23199551e645186b89a470fa41f6829f198e08fc02c84470b820fbca3c88330f4e109c214849909fa12149788ce519d617bc691547987de23a446794790e223412a3cc4ef09ea33c46758c8509d605c429681e319ca123461f4fdd838215526a3c52d09c93086a3a8cf7199e09dc5f74c0f89ea3f72367c5910d9d302618e94cb1812332c6078ccf05ee302418e94cb1996303ca498cce981f0c7c66a4c09863a302460783270642351c61052518022381600e81749a8f524c6c64c2185ee36b2607d4cb1afe09d4a3a8bfa98130c74a65869f065e0cec6b082f787d651e217ac2f505ee0c74a658c0919ee0cbc6bf4c09863a532c34f83eb1812332c1929479199d302618e94cb07d60fb419794cc85ef0bdc6f38cd928ea0bee13a8c0885ef0bd468a94cf0cfe52fc17d8cdf04ea345470282f7181e30842f694af1a8d0beea5f82fb19fe09d492842fba97e111c2e0867f047e0fbc1f483eb07da5344a3a8bef00b200dc12d825d0036162414f8cc70bda0bec3f28ce5108e52dc24254d18cfe0fa41f583ed04ea096c12e9475181e006c2c485ed053e2fe2a5fcd151c0233dc7249475184e1124a5f8c77092249ac9d188cea99f533ca628d7ea99f533ca62c3e907d60fb4a69825a85eb0fa41f583ed05ea5314a6794d129a7007418d858b04b953461f583ed04b5533e1f583ed1996533612d806704ea2feaa65c3e907d60fb4a64c3150626162c00e8262a98f0fa41f58df1293a359aa62c3e907d6379c67b8e4f1c9235fc1f78043296a1a4418a831b069638b418e8349002a04bc0118cb31b46371c27882b104921fc43e7883b02ce059459281c1032631dc06f82fd8242309a17acd1507d20fac1f6823f05fa379c7008cf71c920fbca3a8c27089252fc63b8491119e20cc41e87f324d60bd412d825d003616242dd829f0fd217b46aa54bf9a2a3804224805900860fac1f694bf1c2e09741f483ed0b1216ec17d8d55298702a414f54bf9a2a38042248059008652bc6aa82a71a2a38041f583ed04ba52fc42487f304920c9c6e354bf8b1216ec94d94b78932109a60dc09b01990bf617e94b7183651d46044c1b98364946a3a8c2a98370bdc61094af183617b4a5f4c1b85ee3084607868918353086a3a8c1498370fac1f6825b04ba51d400d85891836121c2968c20981f0bdc1f794c1047e22644208b139a2a0fac1f6825b04ba51d4029801b0b12303c60a8485088e126445242f780860fbca60823f08ca122c2f58b1305ee0bd43f2889b107622a49288406a98334541f583ed0b7617041318067181d2c4e3c083e90f160fac1f682a129821624301826300360a5a17bc48b0086345412487f11076101c2239475181d0bd61f483eb05ee0bd458954c187d20fb415082a7053252fea3a8bf8a96f0bf4a3a8bee85fb08fc68a83e907d60fb413a825b04ba336466f8cff00a6006c2c4858b0b760fbc01b844d053e331c2f682fb19ca121424c88a50f4e21044198899119e) (ReplayFast.packedGroup 6 0x122c2038617089a2b7a464c40908161c445888d830b6623246bc4b118e220fbc2f6848b1ae202ac5888be50d9a1ccca6c861497cb16042428d7f0942111c6b64b1185ea08ec33c85910fd212142e284a11ad90bb615082a3291634e2140c0430b620c7417e87eb101648b4588828105420a8ca458c8e85030a04a728c8e85030e941768283050215ec406c00b06050bb61d282ed197217b4406828700160bfa58ac2bf0b6617d431a4b11808616c418e82fd0fd6202c91682f5026a2aec15183a505fe0c0c2bd8ae5849a0a0a55dd4e505ea09a46aa42fd85ea0fb4124826905420bf41734a3787d228dc5888c93064e2b941d28aba96230cfc5764a3787d628dc64984f51b12367ca488d6095bf538c5fd4a3785ea0c9c51b8abb09e213d41328be50b62010c58a8b11056209243f688a915be29ba5f2d4db1aba353c6a885b329192c4672a8da91c66355c34787111622391256fc5eb09162b7a58acb15295e39147118d9b0b02164438886d2962b35746a78d3d1aa2352c347876f0e222c462c086d295bf186c39982b91aba34f4561c7110da12aee2d88043191e52bca4594db1c8a32941508cb90bd216042c8848b04921fb445492c10c36526465f4a37864e0bd41f483eb07da22ae1d28abb049a2b7a04fc0a119b230fc588809f19aa333c66588ab0656524c68248ab87d233540508ccb19b230fc588809f29ca331c1d283eb15be0bd43fcc3ed049a2aea04fccd5199e332c18e809f190a0d3468285ad0cfe1fe451b8cc7295e522ca6d8e4519ca0a8467f85e909161ce496086bb114622aa51bcccf069a34143fc8cd5074a0fa459947f9809613bc6758cf10286491a04fc31d19aa333c665820f042e05441a9809f038207a438887f90542522c66382ab19fe1d3c56147f98ff21ccc6918ac319fe16a4020813507de0bd411d83a50bda28dc366857f0b0233dc2e18b150d1233ac3b78ce50916028c96a88e50ffa126441d87b1080e014c0308445087e337a58ac30310261f9a51bc041026a28da561c041026a536c2d98cc70d9a0e9451bc6790d1e0c0c675881109e252023fcc1350ff233fca6d85b30e9e331c36683a50cf20f744f2c303101620923fcc9e50ff217a42f68be493cb0bd42458ce5295e146428f8cc709fa111422b83a519be0f7493e884710551fe62d48041146d027e0208cd5199e027c2788ceb19e21a3c38887f90542279466394af29b639146728cff0bd2160424585a90d9a1ccc51bd25d144f111428f49e585ea0fa41f583ed074a2794513824d146d27961d283e907da056456083e907d62794406c24d05e91fe617a83e907d60fb4a458cc7074a1fe453d824d14d11fe615587f90e9e33fa04fccd507d2027ca458cc7074a2cca3fcc3e9147a0fa41eb8b3a813f04d418e809f0af615d433c868919d62fd466a82a118a6122c6788ce5024e14b471384ea813f335418e8135054236b466383a507de0bd411d83e907d60fb4181880d10261fe404f92d519d63394678852d1a1a4a3c58a8ac319fe17a412885a90fcd36b6a5794db1c8a339467f85e9091616a4629409f8f021de443984dd0a42027c6d6854d0ead36b63a78cf0813f154c678405b8476027c02d800e962330fc66582f506b23354a728cc7074a2c42691ccc71c8a34562c085910d992c461f483eb162134461f58ae097cb391466348c98e9e530c36644bd88c60242050c3e907d652d405088c919b230fc6758be5063a12f4682834b0d2236b4642831b1a2a13c400a8023003a0bb46428ccf19aa5394663804119fe17b41558c530916339468887cd1072102422281271a4602345f74d23888a112466f84a1097534460b381650382064c06f812117dd314e02083e9081620f441b87d11152059c30d88c3879e2cca25ec0a1296a232461f8be5063a336425e94cb190a0fa41f5831b002a04bc011801d19d613bc33e88c31a461ae2461c04109de19f41f788c1118e228c43487cf1076136c0b3840909fa070422280e51186379c5fac2bf19fd230e17a823b0bd216242be84410b8a337a25ed4b519d613bc33e831d07de16447228cc7097a33fc5fa8c530d76230443484dd0a424a3c67285ef11852fd625e8cff296a3444642859119d613bc33e831d07de2fd435d8c538e66530a5fac8c1009639146638781042e230c2f78ce5015634342a181e317e9230e17a823b1c5a1fa225ec5911c8a331ca5a8ceb09de19f418e83ef05ea08ec2f68c53000a335439c82ab0d76491446088c310761fa4454840b0812171430a848b088a337c32c8ce5024e128425e4c538b22391466385ed296a33ac277867d063a335439c82ab0d76491446188711152137462992c09bcf19f46f34be5a96a0fa41f58313283a0c5400a80230d222f92922c3ef05ea08ec3f28e2d8b8633da6f3c4f110e220ec26e924518a71484245928f19c92f966828ceb19b2321427880410cf233541a18c5317ca530c67f4c538f021de439987530d760afc46380e50f9e31160e0924097cb0d0c39c8af89193028466c85a319ed028617982f5014216c42d78c5281430f8446494e91bce010ca5a82f504760fb46598be51c5a531c1a2826501423112a63c2f51c9e36b46d1c2651b45311662288baa94b17b430b525780360382685c0451a15389e00a802301bd37c6205925b0c2d34560978d149bcf)))) (q (q (ReplayFast.packedGroup 6 0x13f42908441090e399c73485c10bd615f473688a30f9a1aec920823f8e6607042a94203868a08e4439886f10d21fcc46088bb0d761ae42ec86090af905961a282390cfa059443988690fa21fcc460924111761ae42f280c9171905966388345047219f409b83f509b6137427e85210882121c7848f130b8202746298f1f083e2e34236857d0f9a31142a640bd8b3a15fc6528ceb04ea19f409b859d0afe0fd40b286f9047e0cc410187cf10e249040e08cdf089601645c680bd0f611be62c0857f0df221ac436884110a21bec2479051090a128424c904f118f17042258059084d1bee2bf8b8d0896413c21f8b110932414404e85eb08ed1be626d84dd09fa14842208487209e331c8284203918e19f435c86f704061f2c4348cca8407231c33e86b90dee059435d8733026e0fd492081c1189621bc101855520a9080e11f85d90bca15f43038b8c82cb19f409b83f51a0233f482c83311a1a0c041818d11118e1aec35c87910e361bdc37c8ccb10e61f4492081650396071c0e1818f0e7e236c46e8817040e080c02d86fb06bd344633e813710e2323c26d4d0d8cfa2044405887111821ae437b8cca99d715fc13a827704de33ac8358cbf206533ae13782770cfa04dc2c0859d0afe33c46868ceb20520d8412f906105860b342208b11206e13f4831823d055a232c26d88710ff934362bf8261205133c61a18d910396231c3e7924099d7112c02c8b8d091e33ac24384850a42126426e8d35114933ae83183612059337e26d84dd09fa1484220854d2115332e33e81371897312c26d4cc7891e112c5c64ca5994a09d413b826f1e823cec65fc36104c132e63928752994b329419883451e7d329633e813707ea09bc13a8f3b1e7e3d44130825f047e0d5c16683011e7a202c40985ed11821f9c2ec86b880fb01f47a982751ce5326e096822480fb01f485782751e4d01f6017807d1d4e324c09b8ea724d61fc43e7816703963bda649c33f1ded01f609b85830b0215fc01780150026004413a807d091e426c24384851622148424c90910b82112c02c8427108a21bc64784d880fb04dc1fa8b8d12ce112c848843f0882128424c84fd213602742f5847710ae214c3e8800f10de015c03e84db206a0594344905b063a0c5c1b0906d066a41ea5fdc48f08ed10761b0831680f716745fd807b23c642b47db841d08df0cfc8ce441d826e00bc93587f10f9e059c0e5919c80f704dc2c0859d0afe00bc009801100f642ac7918fb504720d1420e88730fa21fcc0b292411176032464d441d8cfa04dc01780130022136c26e84fd0a42110424391c5239e016404e8c5280f719f409b85810b3a15fc1fa8c931e9e39bc11c834500f6314c65284db09ba13f42908441090e3e7c7d2846f171a107428a86f70bd651e42be4ca5868a08e443988690fa21fcc460816511761aec3098c9b810e2e3203dc13700b23e7c22084fd09b621cc3e8807b02c9314e1a282390cfa04dc1fa87a5001e23044398c52992731c4649834320ed324e638867d026e323c26d887310d21f4446092410d76070439985552149323e27e851698e319f409b823905660d1445d87eb0fde21a44518c5389b6314c35c4c5f8dee146a5fdd01f20423f3c79a867d187249ac3f788a30d722fec629c6f7189713f428a4c3986823fea5fdc67d24d61fac3f788691146135c35d85210e66152c80c4bf58922101a5f2c6cb0ea52c5637a9448962316042bf84a1087e2b9600d848495bf010c1244ac5813a17ac247921b08ed209e12483dd104e1fb255dc03b006a399253dc28f03720eea17cc13b064e0c0c17c824894d300fc1d28135050e1fec916880f0fd60c0c2ba8248946f0d2ca1a490d80460392464c68f0a5a4c1a455c8a3106b0c0c44283cf0d750bfe01180e085fb0c0417cc80b0fd50bb62458c7c8503049c071423b813e08ec17a82691b8d09463a7824f8b661b5211dc09f0142083c10b828118be313c61c81e5008616c4193813505da09243f587f10fda1fcc405883b11520bf41a7835304a20c0c33c823b18fa1c44a5b8c708477202c09a83030cf215ec17f922d07de0bd411d83e907da243462594cf09161fe420386170e661c443668581053e31dc04a85df0f4a093c5624251826a0fbc1f583ed074a312c17c8a2904a228e217cc3a5299e312c09a83ef07d60fb41e78c710ff231f43a78b2715b2094617c82508ff3122c2f5861a84a30bd411d83e907da094217ec13507de34443fc83a505fa312a3fcc2f507d21fe217ec2f504760fa41f682f9157a0946128824f0fce1e942f48095053d0bb615082a30562312ca508c7c8503027c050828105da02846b3832705ea0fa41f583ed29ca22ac6a042ed993600fc6b3832706a60bb441a8ded0b560ac417e87eb245a202c464890d826a0bd41d285ed15ca0bfa41ac135007e0bd411d83e907d60fb4a6d8d4105460e9415f8b15121a29ec5348dd7049e028c41a92d485db326c39982ed1bda1d3c6f042ed807e0c9c2d582b105fa1fbc41482ed119353946a042ed874a0f6a140c2f5008616c451b831d069e0d4c17e87eb0fe21fb43d3883b11520a0464982ed157623242788d771af21a3c3888adf0d9a1ccc3a78d830bda186c30a8401091619646b894e10a5a2fec9558057093212846bf88a51ad92b7e2c085b30ede35fc6c18d710bda) (q (ReplayFast.packedGroup 6 0x20e44518a070d65016e6c48e530b5a102c41c88a31066202c41e89cd17c6158c2ab85611c620ff49578d811aae19fc3e885ad07de0cc444281350d761ae411481a712c60c0c1808529079e05f44418887102e208c3f1944f00b64ed26cdc17f04621e54a344d898ac22ea230ec3930c39360e03492ba942b13d42778a15196d35fe3bf87770ac21d4c2a547af8f5e20e2604c57f181135e61a28cfa9acf0cc42b0940d1ace152c2a68deb0e6607042d686bb267a22126bbc74f140935c62da935a9adb12342054d678ac6158427a84f31bd638c420b801509cd357620593a315bd355e6658cb69aa3158c2b0856509061204011859109d934a62b08565016a18042444a1d8d220c6250acccb1c6127364e68a078e6638fc502c5610a9527364e68e3f140a1dfc3bb85610a96284c5038a03098e38c497c868f0ea5284e2b0854b1c9a1dfc3bb8a0b1bd6283470d848f18f6322c3a94a0d8ac2159424184810026160490f4a0b9a7a122c70d49cf8ec215ba4e6c9cd1c7e15844e78a1d0e9e394c9ab8deb199628542778e30939f311470d89cd140a159466589cf098e38c24e6c5610aca311470d89cd143a284c2338a0a939b32dc6228e1b1c7e15842b2874f1ca62734a068deb09ea28544e7ca0308ce28324e6cdcb196e084410c85610aca31ec0f281cb1396273c23389cc9a47158c2b08c529863158c2b08565087610f42c4801b0911286e99e86ba859303d41644a05940a38fa507c45b186128162b0854d0ac6084410c85610aca286c5078a051a52348c2338c7b1c9a386c24884811bd607942c0935a9a9f1ee42b74d4b808633ea6a0c1370cfa4b6269ec5610aca4aac6228c7b0922393269cc1eb14ad34d63cd93590f734d8c33347ad8f721eb2691c5650ac6283c2b08a1b188a348a694c5650ac6283c2b08a1b2556348e50284671c353446008857f244134360338cfd808e498a678c14309d933ae3a7854a99bf20ec2034ccb8ac615846474cc78dee4bfa659c68f25f132960f2854c991f050c2734c718ac6319e9a286f70a31317e3888518915719fc09a8409106620f441c880b0fa222aa629c3fd255d312e6339335189131162b08565187317d42404c3180d210f23a0c7950e812fee39781bd07812e361e789e892cb16a46f849638d0e1c6c18148db80e64e1244fc79f24e9226e0a392f090e30acc45d4609854a3b22303c607065e0cc473a46079cf60d1474941c3855e070a237c361062510a61a082af04911036391853e838f19d431841c3867e072c91e824880fb17d4242407b8b12097a02fc601090d017639b800d809a0124027802f00260044262859d0b0216dc2da840d00f60034279807d08de3c9c96692b7186a30dc7398c311866324c159926b0fd61fc43f687a7107e1eec45486090af615e434084c90d0a059478a8487090a14cc25084a309323c2c215800900be017430381c1038e070c2aa82070e6610a2303c6070195182693587ed11521fc43dd87eb10d220fc159813702ca3c542438521191e137a237c011002600bc00684f300fa11bc13a8f5288df0044009802f001a13cc03e846f215e42a430482b520f518266828d090b0216742bf86092136121c299827704de41b443890348c1317ac24786090f6e1ef441f88af0406185c24c865909711826247809d017a034408581c10976155424c8733158911be0088013005e0034279827500f9107e2a685550e46107c3a941658bd6123c1018165017910a630a865d0cb6227a03ec57f23c642b47db8f2508de01f205ec09d091e033203ec01104ce43b412f82c3059a234c88d400d8b02003480f90211f9e3cd461c82b324d640643f587f1107e1eec03e900f090e121429985211e6a406441f807d201e21a433e8cb3196e128c2eb8cb3196e130c251810b0a2e136c27e842880fb027424782030c120332006c57f001a3a2c73a8e8d1cb202f41348e7704be0b0c16688d31cf100362c0859d0afe01f400685810afe09d47e48fcd090e14cc6448c8504ee09bc7e08fbb10e3098412f82d506d21e34389851e8853137c3c6800b085121b62a581b30aa91bee2a585550df306cc2a346098932042c25d46078216130c2ebc6770f1a136e28f86e90a2d10a606581c10aaa107e3ce851e801b136c1fa85eb091e09d47e9867d1f9a107c42b8853107e1ecc42887bd10de10a47e3844109fa229c24785eb013a0fd400687e50b863eec2eb861b01a21ccc7ee45d785420ab47de82cd0535003600684df0a42152c3998fc3056a186a214c5c10896258c44d441f891e17ac04e83f5040611e424c84c7099a10fc7e385c10896016421489630f510596694861680fb09d4794407b805e004c008807b00fa059420f8f371e523ce433e85d70fde228c92c8f2c8baf49e4796441f883e136e13a8fd0883f16042ce857f07ea09d47e9867d083e3f1c21f84411622126427e8fc90bd6123c1018b8d12ce214c3d988a310de1f9426b85d70a421acc7e687330a95107e33e83f50b82112c4b28b8d091e3f2424384850a42126446388451082228c437889909ae181c27e8c5f0d65080e04e85eb17f505967458e751d1a396433e80bd24d61fbc45192591cfd02f61a08e7e80fb16042ce857f005e004c008807d017a05947528e5b19e23a5a0b2c67d026e0fd411c834502ca39c410184db09ba) (ReplayFast.packedGroup 6 0x13266068d0d1a3511be123805b00ae33a4264888308de49aa441c05b110635d460c48838fe220ec2cf88831bb6124435ac44d119d132602d8e251b76332c707867d0b3e1ce493c83410fde228c66386b4847f20f441b87bd1152034411f861a848f00ec018803d19ba51045f9405780ae30bc02d82751a05015e710804700ae381467e4057813a0fcc6658e3700b60c7412383471a06361c11c803b1a9604ec3f587a500a6015c67e8c2e80af158c2b2805900ae0d6670493351a65091e18e8ccb1c6e016c10f87851b56091c1a58dd11a060de46c382390b4a00ec6a5813b0d120be43f587a5074a202c0298d5b06020d644b38d32848f1ddc3c28246844705bc1118dd1055e340a123c71525fd088e15a82b319ad05be5d4840b1ae205bc111803b0991088e57e8247199633bc02d8d71122a335c6bb82231a1220e4277867d1146331c35c83d30d65091e6bb82af15fa016c6b889151996088c6e9805b1ae224546658dbf09de091c6658dbf0cfa20e44518bbd998e1ae257ecd711acd24562d285a319b9132601e8cdc82df102c5d4816f00b635dc6b88ccb15fa0aec48a416f99961584675816e88df09cc1348cb682df00ec02d85a51ae205bc7128df3013a1234111883d0f7a0334085826904ea34dc9888c3682df00ec02d85a502de35c42378223107a1fcc6a58341099111be01d805b0b4a08e40b78d711bb6377c4b58d6b07e6027409d8689065e352c3f5880b0f4a1fa418185e90bde0e8c6a282bb11c6346c02b8061181a283c6ea416f9ae2016c3bf82191a460504128816f05760f0457e82390b4a00ec23787eb0fe220ec1118ddb1be6377c4b58d4507e619f42f787e88447016c1118bbd1c1e13bc7124bbd8ac61234505840688df352c5de827304d20c746d7846f1a6d088e2b28d6d0812088c222812b09752ef66a5827304d20c741a083131b1e0d8468b4afd8ac6159466e8d0919de33a466483ef0b4600f433e84ef1ada08f42f788330fd224662e185c1122f331499a8ce282df09446918d7102de245666e8d0919de33a4277848d15390946348834b04a1088e7078ddb183238941fa84ef11d105be01d805b0b4a05046918d71044624541a3891704d209d468d8d371a4a34845fb848d09de02740238d6d02de20f40e087bd01a1245e3488250922b016c13982691a25088e01d85a50472050469182451ae202e41118563043215842b29335177a02dc139827517c236546d08d9d1b3230041f7848d088e02740238067080e00b44198919122a2bf448b4be1868e1dfc10c8361078250725dec2cd29812ed6a08840689ab1e9426a87e897532ed42054211842208645d44bbb8ac61594222844d087a01a45f64bb784664ca25dac211043202e45d4c1e5174f15842a6440b881632c25d0c5630aca170c2e08c8d266a328a5cfc46326c12bf626884210f49283e2b18565141d2966078942894af118c28e496b8ac615942e185c11a364cd46ea496980ce0d844b3c2cd04b5023e033808e8f67158c2b28d37266a382a2e9c5630ac233c2291c141063113261978d648817132420544718216196425f440b881600ec67a440b9c8e332c715867d00b61684709809d0ba61ecc6b88de509de12342b185610aca2e9c5d48b9f0816134423885231065174e04e83f31c8e016c721848f199638ac2d085630ac24d5c6ba8de5184a13bc22688cf174e2ea44b385d310651ece11c8cf4899332c442a8e13099237922e9c4d10f4a174c6ff80591aea30922e9c0530ac6159499a843d1a4e116402b8c248a4720fc1f9852308ed1326246803d00b6168c6598e2b013a0fcc2b185610aca13245d38ba9173e259c20584cf09a211c441985238f4a1fa402984211a7913266bc848d007a016c2d18cb31c5602741f985631afe295c72185eb0992148c26384cb099a2ecc4b485d3176a185c4538d7505ca1e946128079136d174e2f58be107e6155c2b286590f36159c25f888b1122042c45c9217017913262f585a307e6158c2b0896b176211e4264883f0f6620cc45387e5080e174c30b4a57996638ac6bc8d7f0d3e02e43028a5715fa296467a4afd8ac6084410c8523098e2ecc5db87950e76237444993191a7129666bc80b90ac615845d88bbd0992084410c856103d6370c52c83cf07aa0be457e834b1af9295e3028cb31c56084410c85610aca07ac3148a57098e2ee45d18a591b3e2eea52bc5630aca295c5d98ba1176a367e1168d898c7e36063cd93ac9aff158c2b08aa1098e2a7a6bcccf5055e370a6bac56308c6145a6b3ccdd055e36ca6abd3630cc9352e2d2803b049134f62dd92bb1bfd33ee348814106960c6265bcdbb064e34846ce8d7506c2480a50ac5b115bd284e2b085652555220e64582110432158442a8ca480b7220c6e58cfb0b62010c02d85630a321c446d38e3f142a0ccc65b8e4d056209243f8883b1426101a65bc05b1aee38fa63dc7e3112e15a25f1c0610b8a109a50ac5631417111428b405b8ac61584729805b104637ac69e85ad1416386c726848d1c7e31ec50a854d0a9607040f18733196e01046bc8a071c620ff495792f91b0219e46b34a078cfa286c92049cd809a105c6bf49638aca117409384ba80b7016c441cdeb1047158c22e851680b7394c50a8d4b00b51f463cc856f26361c0a02dccc71ca6016c33e85ad0816))) (q (ReplayFast.packedGroup 6 0x4882244c0431989118664589cc88bf117c411856308c2122462f84d0891332cc2b184f118be15c2230c45f196613b424484f108c209cc6d0448988be13b4411846104e63652230c5630e22295a22fc4ed0b4a08e4411823f07e211842b185610aca117c68d8df3068a13cc6ef83fd255e139c97c8d6b025e008c00e858b0cf216442448ddb04ea303497d835704be0c04407857d059a17bc6a2445f89da00fc2d282391046054411f83f108c2158c2b0856509ea111c71d8d3707fa4abc27392f91b1604bc011801d0b1619e42c8832d0912389422f830106ae098222fc811101e20ec2be840706a6117a276c82309da337427a8d0889db13b46598cee8ae3368413b8c1e89db208c2788cdc89a3303413b8d94847f08fc2b18565122d08fe11f8275141908fe5078db7141e338c11f8afd123108fe50784d11742162c2d2823f09da00fc0e18cb3154213c46ea84c9142513b62b18561025e04dc2768aa089a32e842c687b30ae2283c26845718ac6158433e867f15424abc50244d199c608e468e87b30b422e842c5858908c215c42bc8057048e24642e98685154237dc1fa87e90bde17ac6a484d11c1115e667189671a3a019c3d98ce30ae2202c1a2857904b616845d0858908c20b346a486b9011e375235cc2390ac215941f787e90bde12046fb45719a3a168441988c10ae200fc1a2808f1baa13d420485e50d712e866c18ce3174e28145d0896784e6259a5d3cd831a3a019c10f878505e62e9c1bc8260974f360c68e92fb271e338c2b8803f065a16941618d1d15fa24641668d49054a026c12487eb245a202c142857b0af12bf668e877f80ce176e02292608ae3347402b824708de2462230c5bb0b8617042b885db141a360c3bf846115fa2812230c5bb0b8617042ed8a0d1b062e8423089669743360c5d34afd864e36da4b4c361062e007465f45db8ae217042e185db0f661dfc1a08968940b158c2b28afc8bb713242ed496ba406343a2edc5c10b8609dc4b344618ae217043bf83331b6d023e2308049011d17661ca85188ae315c4411896a8ae317042e185db0ae213d42788ba10f6515c650285c10b8615c426487b28af30d5c1b08d6f026a0c022b8c5db008215c42bc85d88bb717042e18a050ae215e4123877f199613240218aa10f6613bc2ecc5db0bb24d125d3cd1d00ce32fa5d0ccb315412c0e0f1809295fb35bc99a8d0e9543158c2b28d25266a37ea509c4610eee1e14a428715263d28362b1856518264cd45fb4a058b8617044b382730efd25a66db85630aca4cd468b49678ac615946cc93351a2524662b185651895207e1a3922e8fcb0d1c3d5c141009605d23bfc5630aca24622abc0a90535134615e883089931c4497f447188e20c841998d6488e3363c1938d6288df047c988424780ae30f41238469197911b61b0831488d3159433a846e88bf15842b2846d08d22c0a123c057187a134402d8057187a091c2388963193d091e64482390aae091c660845f00b62e842d283f30fca20ec4118c9f0086122c203424780ae30f402d824708e213242db8c9e848f155c02d8c890b4a015c61e82470afe16042db8c9f00861a14654848b080e20cc916877f19220ae4134883119191dfe11c82a7119609d4161826917da4e3c64646858ac2159405584888aaf17ac2f68ca91a523242264c44508e248e464f4247848e322402b8c3d00b613248f48c9e89931324268ca131951132602183f50b4a08e45d08bdd0aae122c2038833107a20dc916883f0fd21fcc45486850d021a2464a84c91922028c15392d5119611dc23c82490c2e49741e481ab075a190c32e881e899309cc1348275192e32344b48bec88df049c25f445f8ac6158433e867f195a314c64a442183c62e9a205c23325ad088e11e859f2945015e02b8c450445091e6598cac8447091c11f805700b633d46948cc9141a3374248803d0b3e088c2038d75088a111c2268c311825088e2f682ad0136124401e822286b31eac20342479a0608fe02b805b047e102c2108cbd06b2091c6658e3686b3158c2b285c30b820d62123c46f1a52091c2d282390ac2159422f85e9090111be04d8d29048e00ec2b085650f6e1fac6a5827504d20c746178d33008e4c4408580cb038248ac241445f87ea48b43f48fa30d1219f41d18d8719f6395a210c40b00ae34a411f824700b611bc26484d10aca158c5d08cad04d2323499a8ca30bda026c01d85a5047209d45f6812b084212ec248845f193d134669484cf81720b02264cd5100ad11c65dd8447194510861fa85630ac215945508a9b153e134421084cf25b111be20585ed00ae34a411f82470076016c2d285610aca120c2408013004616043bf847124d609d4134831d08de4d6c26486170cb2178c25f84070216245641e87bd183511c62f685650fe21fb43dd88a9183611c430b477f89224d6c13a8269099111be45687bb24e2526a205c0571a5208fc1238c911ab6102c69485610a9a354a205c1c1007634a43bf8219078234fc20587f124d649e41938d5f19f634ea205c7bb1a5215842b28483090202542c080d126b612446a2424785660a946ad423f988a015a111c561047d05be41f820280af102c2b08ba902de088c02b846f091e091c04e85eb00b6167c48a87330c3622b43dd80d10382153248aca050815220e023930102e9) (q (ReplayFast.packedGroup 6 0xe5438a44d182fe13448ec84f328d11ab684684492109067e0ae85e10f2e1ab40cf47018e0a1d7c3804dff836613aa6fdc7950acd37de08482249be702b414d4df1a5e2151a5e3cbc70d5a2c020d5c1ab27c2319a6f6c547042614425dec17d1779237e118817d1bbd073e39e88df039d37ae3578af69bcf4c5ca374de193aa0e4453744978802125a0e9c0c907a2074a3d6c54927111bfe3d680d082f305e437f4a238186288a6efd3530ad1357e18292549a97062c1be4741a62e1d02550ca571542112c0ea4b07830213fa51acb071a9628d2583c15702b22c1a6a5c15d14c1295e52b8d5f1bbe42b20eac1d51a95377e198834520ad206e1f286e31036516a6edc30506a5375e26384fe9bab08d42b24dd184623472228c40108a12e8601181af1741372e18292f29b7f07e49404dbb860a4bcc6dbc21306f936ce11683cb26e536b63cd85669abf295c7e74aa19542357a6d5c3d11495369e226844b20f9074e0ab81d29b4748cc0c64da18766089268ec79b1a3a15ba3eec7dd0331367e0a482249b3b454c7c28f7b09163df239ac735113936667918f11091e39ba6cac5c50855364624588d69b0f06f40da84ea9b07062c1bd4d7f9e4646e422491c497cb52ac3f64607a41a04420f8d1cf1f6a12348dc41d58c0e3a341968ed483a7074c0f881d483e71df43ba8be4833f1c1446887db0337067c0f9819a9af307e40e747b3868a13d43d9456d8f2a15b26bbc9f907222e1a6b7c39313f135b603782609acf45dc772844d22b5357e8488fc70662413a6aed0871ea2123484c4d5b8c1e2d72069c0d3214d354e039825e9aa31c441d04d3780de34da6a5c6071d4d35267858f25088e3c0a6a2c0710a1611021aec2310dc205f43cc856f111e1f5c40b88cd06ba066419886fe9a7f1c442dc4d3d8f3234ee118856e9a67417c6998e949a733eec19890249a6f0d9c1304d3388924182697c0331d3129e653c860d14e134b60ae81989a53050418b4d27889611348d24d258e22147a069d08309164252067c0d30006033a690c34703c9347644888b90cbd0b6616c86569a372a041e48a949a2f3e2c2458f889a27344c83f848f1e89344e248848b1e91343e2468f929a0702a40704cfda37a474c2468fb899e308d40f24ceb89464a6a674c069087d338e09a83009997006c14d4cc98b0615fc1b08cbf003a0c6a3adc2410eb5281e2798a0685f31a2417c4a69865229a2663c33d25a1331611893da997b0ab494c4cb78b524972656c3431b2132a603791f299471e4ca25456d879215b264fd475250d32561f69266941f05245074919846624623d9c5b10f65324601e8d6c847f168c11f489f87d2227a438c23910e132361a6947a8ff316a43fc4c7187ce34ba637c2ab292d319e07a93ca835706ac9ce456b8ab215aa631c3e7252131262d88c48987b0ab461e4abb80862aea62fc3cf28c52c961f78b2491d30fbc47448cb847a232a45dc239117520c615c883098af0af4a1c4c538ac24822625c3211a5931260218406988b24ac4af83cf12011ad62d186b489db13cc2764c3d813617b41424c318a5a121a60cc04702e9116e034845b2461304e34883490da50d76370835c97ef0a245fd449f8ade219424f41258046005409281e101bd2f860d9854297bb0ce419e8ea6977b021c1c39444977701c421e4ba98b8e10fa5d3c06d04492e860ba81e695fb13d480c4adf872a0972550caa1065e0cb48064aa19fca0d1489b4a5794ae450c1a28fe894af0cbc196902094270bd41348da2941f086410b8a0da78a0c622b2c56501fa0892502c24107f2173c07349cda302122c8c5496b92d62734576815713e127360af815913b925ae4e48a2f02ba29124b3c601016a1524243464d8c9a166a48cc0ef285e4d6248bc60f0f261992408c0b30a6a121a3d9c0431ab91ae6054829c8d0b1584a0a45d3a43a4ff42b4457d845a073a2bcc22d03a113b601f8345140d0c0633f830089a31e6411893f3114108fe223934c838708fc27681c300ae13242688c56838708fc22f81c30af2258c66e41c38afa169413a803f1966174ca428ddf1b66318c09b81c28ba7307c09b86848afb208c66e44ed84e609dc66e948517e508fe11f85a3088e13b42be85d304e6335c62180570072072c22f8137066a4d2a2e9c4c90ba51a1660381c317d1174e66984ed18ae015c01c85a308be15f409b81c31b1d15f6276823f088e168c6598c6f00ae00e422f8409107a1fcc02b85a3196633bc6df833f055e2b7a2bcc3210efe09cc13a84c9180115c63cc945089db132419084d104e609dc3bf8bf289a30c8466982750efe3002244c33f0672363a190c4d100ae091c6248cc51996349419085711a6e13bc2bc8d1a864313441238057189233141908ccb1a4a169411f84ed1a6e19f42bc8d1b088e12246384579939a349a2b8c4c904e6344a190c3211a6e0d0468b4321843e1e142648d1306f60c844b544d189a234dc276d2ff0e22344c1398cc489a3117c11f88231a36111c24485a3081220e445184d11a4a19f45de83431a2d134626884ed08ba346a276c4d1088a158c2b083fd255e343c22f85a3091232cc97c8d370cf20cc463344d188be08fc2688d1b0b46122422384d11a36158c2b083fd255e343c28a8cb325f21bdc69b867906624d12268c5630ac24be42738583002a) (ReplayFast.packedGroup 6 0x195425c4e679cce111c7374e8b889a11248e34aab855e0a8c7aa489b824e0c74085877509661174711859d0b061b2c82c82c301f63a2c9c28513072a0b5409682d111364cdc0e0933127ba4c7c9158ead208e530c7618ea71d323a7474f84ef15553b0e55d94c104921fc43dd80cb013602747615047a172531c82394b50062026c06587b7245a232c97283a520a1411e55d826704ea430c872903f874a0be281dd047207613bc81f53379c4641641688605024e18e48308ead266e4fa6a6394c2a66f53945485271a66e01f2813c77d0eea1d541a990270a993a2e2598e2320b203ec3658583025a51d416892710efa1dd43c1875506a214646c1922b27ba3a2a938d4751c461b2c3c19271068e0e7ca6d94809d673acc75082691e3949c622e84b308ae04b4938489b8f161e2444d52719c46049c028905928ea03ec2c38585073e446c93891cd27d233c2938c783073e388c02886cb0b0a1e2c3be87890eea538c112837d24e250d43aa54e59b022a3aa71c39f29b7062c28c54d99e9e099c7b054c3a986396c1548e90a98f42e4a5782a92969530ea6082a51d51530672e82691cdd52d67a7826f1e7540be852826f205d52be85c826704ea0a947b053f5942a16c402193f49d573aac1cf54ab8b5a42b29d1d09704de40b27f8d03304de42aa7f7cfef1fee13bc7f8530d826e13c49865031942a4e8c624502797f648aa75ac3551d570d841a94e8fa04e09947518e8f04da3a52132ceab04e6099475a4eab9d563b8a813d02704ee09ac1389030a04f432c813826f20d1432e13a82672195528e77f82691d5d52662d485a3215546e62d285ab0b6246e2a25c2a3289545be2e4825e9d5709a47555155a2aa13d4278916ea2ab45742799154a92f19f433f8ed09df73bec7408e8509de3a3277dcefb09ea13c478d4efb9e0613cc77d549389e2428aa48c5110a31243600a890ca1a74214815826f1d313aa676382691d5140a633e86ba9d5b40a47798e9704d23ab2814d0d320ee09bc81450d384ce09d4869548da1023f142799088a90b06f4979548186a20df41cf54798f3638126a7c79b1a9d51d616a82e8978b17942f18bc4a17342e41378275204542e682182672171397e72f82a71cb5446615291188c1339c43048ea4a4e30914938546986921d4aa31c69b1b29514601f8e80a7ab17b4156809b27aa0332a1cd4391491513e36585b8a897028c5344c2198422752a24c77d0eea1d5a726c4b31c99219643293c8a8732cd41e58a8ea86b06ec2a64b1b87162c6a0bcc38b02f1404e3cd9012a0c3462c830541d9f220acc83b51039f26440c1529078a69f1e2c3c4818b269e2c52a0acc310a2150461e58b2ea75b051c27350138c224eb23dcd2c30bbe1ee2802d01309de4012876c9f921da292aa01c1a70af93d263be87831e914ffe42d88b4a7e736b49edd3630cc54f2e0a08170a76b11247cf539d84524ffa9c2c7750f064dce36387149cef4c8473b92f2a6a71e2c3c4922b24660d4a9a2c28927cd4cf638c81a70a5148ae915831aa66b0c6c1a952ad8ca64ab43619290a64f216c44652ad8efa1dd43a981f30d864b8a1d7d423255a0eba968d2d1135d4c7e2fc84a309014c5e3c587890bf60a7c90b80ad04494be611992f8a5f70f2459752f981864dc296bd2a316294b464c083cf13354b36306946ea58f1b0c1a952bb878e0f2452752b787922ce2957c04501bd4a662f8862ca23b3fb488e832d20b94a462f892878c56166a93ac8b10e7549c6915802ca4cf181c2b74d95829a13aa030c0611b29498e022808aa46f17ec91b525d886a01d2923c017004a037a661c011198549160b581e49bdb1df43c18deca4831e445c2523d878e2ce2690c1b11a420efa91cc6c306120d42915c78b0f1205146cf521ba2ee3e0c2489158a42f02c48c252098b1e165432b435b82fa0d6a8f9c5c7088547662469008a3a7183499451c58d220c5a8e0caf5166e0f1c52551bd8f322e028d2c0f900e9463e3068b5aa31708b411889c8a30b17ec14f513780460c626bbcd7715e9448e2e3843aa23703e40c38074a0b315fc82c50ed82b22dba857c329224542465c48a4b079e2cda846d14f1fda0cc488e507d8d86439a830c9f70452292282cc5810cad413e5ba945b1641407e0af90049c9b1634726500d8bf212127f2d1c1089246ca7eec0a7014a08927e8c5fb05353f26058822493c74d8c6d649d193a2057c4f14fc7860a4bcc10983789f7b004400d80e49f77012c91280e49f7305f458e4d7982b21e546bc4fa38e3a21fc2944f89803610fa7bec5fb05312c06307861116013cb670281f91e593d26361869c9e5b05649934f25848a0df278ac41b0ade21949cb4f0b89c21a72745cbfb0a992abe2c585910cad2aae5558a9d08ce2aba0bcc17d0dc205e273dc1a518e10c3618694029cf30de41bb818704bd39de0dc829a9caf115c2884e5382fa3812726c5930cad3916306873a9c7f06941e392c69c7717c43174e37836238ce18283be9c63090412283768aaf17ec2ab4d79845215bc447888d0fae4a7c6bc81989c5b1df43ba87529c4b1e2c3c481d902da51941124e238be218c2326c6510c99386e0ac856926a2065a687d18f1a1e4612709c3d51441383e0258170984330845494e0b848a0ff434d859a9c13076c0724e05846205649a993188e0b))))) (q (q (q (ReplayFast.packedGroup 6 0x235c9a484d6aa171e9c21244738abe156c2f58472902b157c2ae8814aa13027423a4405808213c420293492a0f156c2ae813709b154160a1802caa07016421255018bd611e2a7fc7390b4e18520e1c0f503854b9611e92e4a9071afc362864ca3db0fac375878c8c3b08bc040861c80bf02d402f4e9b80e63a6a882c6e90e290bfe00a82fea13b005c01280e09bd747b41314da7a20a441c2258ebe9447031451146ad9bd6369c356499793be02044cb4e9b8b9e10fa6f5cea31d32111c74d4979810e02144bc4baf8b5e520a5d6c6a71bd51a4e34b86930f1927fe277909c8d532ebc57d86a9175926c64ff8081136153f6346868b0f1953ee11583d701820742a7cc16b02da040aa7bc3bf029e1cbc39484e4a6bb03d49ae54f58dce1b942cd52878c464a1a99cc7a126721b9435f8714a47702f491d8202a9e74d949495425845e5092a78c47f095d53be22c94e68dfb1e5ca2e888f1122233445c86fd29db1dac3334f3f9e520cc479f4a1b804a121a442c5ad110a19fc50d54eb8876448ca72c5cb0f19200e07a8802a9c716d491054c784820b72a57d2e905b9528e2f0914aa93301b421e549387922cca401c6410cca200c16541c38c864f240e182caa9031a3c272502fa05e46eaa3acae707a62d32a34c57f0b1218baa1ad043055641da9f6c21503d14f96106821501b633c4922816d28c94f860279222a7ab17f424053978be618ba9c2c70111a2224c69e47b98f2e1ee29a9c2c92792070e433880682d3070c02d416382d200140b1482f88ce18fc3c9860d0e32197c45e882f10ce14ac0fd849ca69f21b46788554a6871e6c3ca8b88a60b13d49fa52fd8bc6198a276c5af09d932b62d38cac9953051465452c7851e4bf216cc5fb05b14a462d89498a4831e6492051bd8f2e46f283ec71f20f90c36397830ca46f190c9cb47ad8e461eb26c1c6f51b05354e2e78d5299d717e467544d587ea1352915c3e727d946161f693e4a233195432482e887132d6c1c48b18a207062c28b4ba9894e2ea2876c74f06a943ae5ad839313d943a61599036922b245420350e59e7a440a7a1d18505813cf679e8f429ed342ac88c8fb49e7b0ad415582b11e793d0e8728f43054e3da2872c2b328693e5e134902e94774c1c2a492268f1304ac3c44a2d947609345164f7189e63e5a555c2af05462aac1348f70a05f477427890209fe313bc27a8ff104d240527b2cf6504d24cac8dd50279fe2524c7e94ff189de13d47e54f659f8a3f5413490069e933d947a982691f6d3c8e7ae8f4504d23e6a761c5ad008213d49a186bc8f1319bc3c44eb3915e15ca726cf231d6d382e2f0921a9aaf1e6c6ab8dac9ba33acc44dd02f04ea099c87447898efa1dd43c4889b12061d4a44dc7891d86181431c889b1fe236564a8892f846223f244dc89b0c561e24207892f168e2d5c5b68b8113ee178c20080871dfd24be3c485171136240c25c865121ca36541ca837f0efa1dd43aa8605024e18e4726892f25223744109850719e20d1c7a44dd1a52218ac2f88783260a14440ec8e0b258d24be47c8953125e178c6e84e4da0c243b26cac7890a3d1f762f08b808f131df43ba889b0fba1d4c363851903e61b0c09382df1c9a36543c48e251d1d318e07a8c628f13062c3c44e258b9209723c4c78b0f121dd43c18e3106f619342e49237058136563be87750ea61b1c36181f30f0643ac16082410bf6193416c4b1f82fe2c7a3eecd950fba0dfc9c24d2196420e1c4fb481b96460e1c4fc47dd9b2a4e146ca851311360b7c72682bb0efa1dd436387550c0a049c31c8395096604b408e9209155e1f74690854924564d4c1a981511c4a05ec40d8b5716da2de459a8b6316ea2b4c63393e12439206e2ac904713d2279c4f989db13f227d438e824d0f36206a3eecaaf0efa1dd43aa863920c2153481390ed17f6054459089f7166a2d8c5248ad307ca05f40d2855f01ea1f72876cd81164627e487688dea60b08d49ea81eaa5cb17bc98288ca9fe325446c089549b2b226c16f8e4d1b2a3a3c12085c9252248e412e4d95913617c416f878b0efa1e243ba87830966115c096811d155e195c97b90eb0eaa0e7c3c18ff125ca14649a78d94a7ab33c49228e24a66f0c1499052e5873e471e58a8518a1d70d247f8c39f1a96146216cc5c905b13c8e9728e5e91370ba432a889b097139de04389f89cbb39bc1368e5c9137226ca3a8e8e99bf41ac7c282a521f5226e22e889b088a049c399831d02161df43ba8ff1266e39dca3a8753069a47947918e5f19be3a8c72d8e911d32167c8754cdfa3720924a6094a30fe2124466f4f23a1724b942f691c7296a4f5485c85ed238e3c8c65b9084a38f099c13a90d9238e3d8273bc77d0eea39da6efc22d02b2377aa1ac2ad056a40e299bc2d10586049c399831d021651d499b94351d46396c7488e990b3e00f48755435a982234c7545337a1724b9499b94b50062026c61e87fd0f7603349eac491210a09bc815533784ce09d44698f60a5cb42e4a5782ad2969471e2488cb6a1d712449ea4e778bf63df4a348e769fe3226ca3a8eb69cbf397c15682b31d213c8e2cf90b904ea09bc9ea8f3a9d6f3adc87590ab04ce3c8a75bcff11d4a09a475b4ff184ea3fc2872c4a70971430e2e384a70cad411e1188dde9d874e1428f4e9fa0b2388a44dc89b05d2) (ReplayFast.packedGroup 6 0x23ac8d484db0a2e1444483821308ce506c48548eb8802241a045c8f5088a00841fb801911d6022c04195791dfa13c4743557987fa3c5aabbc1b3283553ce1fb83f9282746cc77e91a1889646829cfd45f273e0b2290cc10724314e3e1828cb0a6e31bac1bb933b1cf14b3e0d6816b03d14a4634b84e49abb18346c04d139a2635728cfc3951abd41e62d986309ffb3ff483c8345233d416e82d83411fd5416e82d8fd306563efa82dc3290686416a929c78d0a6e55c28f7c74d0e8e1e328b5cff522b213c48b551b9894201f2899c1a5079603249b84e1d8922123470e5131845a4ca2897c5f10be61e326fbcfdd1bed1d0635787409b430db46d0512d8d9216e2367c5810d9d449659189f907062bd288fc68f09d5421e8dc9291210e167c84250ef8d7e1b142cd4fcf93fa0f244f44ecf87da03fc05982249d9b0f5459d4d6b85360a5c1dfc5ff077d2c96592803d2825033604e80cc9a973f3c1949056997b010420340f781fa03dc242480d874a20341434c9b8e9e52c261ec74f2a811d7e911800d081d149e263875f0a4e4ff42b342bd8bee0af435c4a238bc61e6ca7949d7846615aa330c73b258a19824c6d2cf02c5226644c8085010e25da44cc98d0102275a423c6f51a951ff6296946289a73b3c24884d32af21ff23d8c1470a5a4eb476885070b221ec23fec4631d9919e6511898c89a71244767848f225e55dc3fe84d30036004c33c92531d9904a6094924e8ffb170c2e090bf2ae644b233cc51709223b3c89995770b3e123c89784d3016a43bc11e85ed0046006c27e8847225a0fc4a448849108209bc3ff8899217e19e461e8ed10ff9211e2488ecf091e44bc26980af01660f846b584a10a16326c25d44d3aaee124476784d3217e4d841378ecc8ffb2c5412d44d39d9e1244247912f2ae644b412591332aea55dc1f08d6b108e162497b8811090a19dc25284c3025a04ac11291ef1d9a134c3fe8c3d04b609dc1b3911e908f55dc7678491091e44bcab9912d04964e3c3fe922d0fd6134c766806702560234826804724d63f8c19f91248f63204411244d3908e17041f8859f09223b3c899848f225e00c402c88c7291212640e18619090643bc296823d013632f489884d30f614e3e2488ecf187a4e3c76695799d9e1244abb8275209930f6767849105860b3461e90eeaaef12447679134aaeb17f42998486aae7128474d55718d2613aaab7c0af094a120aab6c53327a955ae29a81d90a99414e58884a1244200440099477087d4146250843e89bb21a426e4ecf9d9e00542084ecfaad63b3c247905108ba103c22e9223001a414c89e5051a0a244fc768913aa0a34144768827520a9414613a9050aad7160c39b505384ea414aab4c7a7118d3b3e247845d1d9d559e3478ed18a5a13aa767c40f280a488c2c08ed31d9e004c0068c311da155961978341068a3f827f5cfeb065a0cfc8954feb9ffe0c9c7f547f78556186c3fb92d483a306941e781d0a5af4b5c92a55638b02164436a5561945e4aec51e46ed8ac61bb2aafd3c5063554162c1862c88530b4c12f41f58b5e10a208cc0472a0901ee166807b1061044e08981f5023153b6a76870287cb0f940be87e290eb15bc27d8875111914ae2b793fd0a5555763e288910ad1556e22b84aea59b1e4c96655598afe162c36a4ccb84ba096c2c48ccaa7b74f6c9ac55578cea18ca984c79b26113f2614b80ad1f91455629784e49fdf45547f74bc78b12164418c8e78975b0e341c98af68d531aa45d68bc6aaab518c58a5553927224d401655518dea146aaa7d059253155362fa8486a98f27b458c838315d1368e6d18224a95716542c386349ee71dec2884f519ea20a8c7b954958d4e47828f1c2b51e81391ea31947d06a1390e2d485a30b5a478a715c5a32955379601d8249292a032a6e1cbb5019d367e2ca85870c5935f62c985850c5933d612194c699b30fac0c18d9f19631bac1bc4c75a7d607921f0c3e119b1309601c81cb01a130661e78b2e975f48cc60c4a0f876e283a4b1c5ed0c350c869e9949a811f33d4190808f12c63792047c043011d117ea0988ce864331d401d808f811e370c15782b118ea11a4721408f80b609d41348c2502d20c847238d7d1962117c1a28baf0bca4fd40478de4996332c402b846f18e935f633f867d1afa348c71547418f2a1d02aa5c13709e619f426e55499aa6041c74d47aba86e06c497587ab03d11d7e3af875d098e13fc294887b910221eaaa3c3ed0ca61e32a99c23501b607aa9b8c22d26e106ee0dd953288471e9c211554588aa54d2aa1c157160955062d9862caa7b06f49ca84e92a7954fe0de953d8e5e0efaa9dce3509e237baa9cc8a7294954de2c385990d9954d62db840eaa470fec2d99522aa6706dc0164a1b9436166aa98c047244d54be10d8510aa5b1c8c2a35395837a4e52393c7270e56166aa95c50319414d262d69348a44b004c91255298abe15645e45527859a354aa92c2df1aa511d62af855b08e9548e2fa859aaa4300f4a84884d080d547e336878caa3b157c2ad80a30bde11eaa8dc5890c6154662f68be51175545e2818e0caa2b00740b8551385624b02932c2b524c954461b3818caa1f0704071447590861e9c428883308ea000c20355098abe156ca84534989de10249a4950d8ab6157433e84d691af156c2ae84ef0cfa)) (q (ReplayFast.packedGroup 6 0x126442e892d0e4a4f740d887c1127212e414d875d18ce036c873894110c621dc484485d830224741fd808b12c21eb44a4802b0042009c00c81ab2aa51f06013859327ba06c4a99829a8ebb1b8485389408dc304440158021004e006449884b32aa625442ac808b12c2060448e83e707fa24f407a875d1292314c4ae8905034208b42b4888b0f6a1b844a2817f11f91d7649e8951011625840c0891d08ce319c0d5886110be24b4440888b0eba24149ee827d26a51d76462875d263104460c082ef0056008401380192aa6022c4b088f3022221743e0893d121612c410a820d043624c44ae8929128125761fd83fd2a5924a6045896112a208cc2b4888f10ee1004484888d10b60fe41fe89490a9a079449481510ef613dc28884c7128924a604589610f3e1d4c87386051222031424b490987f60ff434f874509f6151c0a88ca48f8323cc4a882330302247449487c1121225223e0c08b12c208cc1fd83fd272a314c39189051282030ca2f892d011625843e087c5253e224471f856b1246257436390e6925323cc1198181123a0fec1fe8911018a4eec9cf87bf04fe217c4968c6728352176088867510b9044647980270032037c1fd808b12c21eb44a480b9030224744a88233121224f408884b1126104460c0891d01de2544119856911221f1404281109213273c633461d846604522c2cc672aa5022e4a88795011623cc119856f11221f140c0891d01de242408b408b811600ac0108027003216144aa860d2aa5161604589390c260b94488408b927224a44aa8585120a060448e861d2aee25246be888b10be319c49e84b101151876399861d0a42152a6becdfb12a134760778c7b846650bc2b7461d92a224a44aa87950b0a241430e83fb07fa25249ca892d128236542b79329111a0f341e488b11222248c39d869f0d4e257463d81e3222d31ee0c080270b260a7c33a82c091ab0f3446a492f8c82355a494c951125e25440c0891d117f19046c046e187f20ff458a892902fa23f230ec3fb07fa1c6ca79458d845a1e549b593fd0add161639985850cea35f22c2c58d0c3a161425a89548c3b254411687951272060448e83fb07fa24f42b7888b111a217c94f88b118ce4f244a49395125a0744247957c8b1b2544116879512720704399802707ee00641fd83fd11e6037c7cc856f0aa222349ca929f0dc224b22c2c951045a1e5449c81c10e66060448e83f707f20fec1fe8641117e183496188f31a3a223425988b1126255f449693950aa2470c22391b48303161448291eb127a06044a8822d0b1a244449c861d096e255431f90128c3b47ac0c082e30971165e28b84db0a21163616f81808b0b060416f818105c606044888f8b12c225548f5893d0b0a164c317823507f60ff430e93950362252449c8c7b0c1e16341fd8467105e388484c8273059a165c0938cde8c3b24444b089550f2618fc49683cd122e22d4458861c9f1706041fd87ad129224448f5893d05c625547f58f8b12720b3430884672132443c09382a51f4d3fae2c285930c613e2e1fd87ad129204ac49c861108ce438c84c82671e2531ee4aa89110b0a164c4b0862f0c1e04ac75b485d87ee0fec7cc893890b355947f545018a0207923e4c79701e218fc2f087c88e0b0da413046dfa96a09d4a6c461d8c1e51ba2cbc3ed05a634dc112450183620c6a24ed05b1ff9126e3cb85e10c3906060c0864b2af506064a888f323d624f449c85970b0a0fdc1fc83fb07fa08cc42c8949272a24b424e818112c21e5438d856f111a22c436f849b0a0225744a086cd0d4e1cec24591a68dc3030c0e84501aaf612748f5893d0dbe126c3b588f3127208cc0c089610f2a15bc44688b1111e21f41fe83fb10b225249ca892d09761b8449485010a262512370c6eb0e091b7e47991eb127a24e4119818112c21e542b7888d1162222c1fe83fb10b225249ca892d2af6157ca3886d90dbe257437089450dc624a4382c7a10e0a184cac147058e361cfc39d83c90d3e1c1449146e18dbe25744798233030225843ca856f111e1f5c1fc83fd162a24a447e8513177a24c236fc3f907fa1b8436f8929162a25120c0c3fd07f621644a49395125a0f8c2b088f3046647ac49e89392af603c42af83ed0f3e314c39189050f1a06940c0895d0f3244ccac14181a3da1ba44948945030231ea24ec8f3046647ac49e80f110ba1d8424e89cf90be222c2b4485d91e647ac49e823310ba56042b7485d91e624e4abd80c52b052166ac288f3046647ac49e89392af603c429084671f16181442c8495018a2444314854a90b3216442e885f1122273c24e4f8ba3d624f449c84672af623cc01383f700320fec170891101c203146898fa705623e2aac2c9392af6009c00c958505c20382ac2c3f707f619d47cc558385c22442ac0c8910f8a517a045c08b126155fe0af86af039d55f61e7946eaaf747ac25f55798186102a8f5c65523d553ce496871928374e544a451eb87f20fec08384aea353084c10581e8a22f165c015835506a60e5418d490991e6020447e408b9282022c505844507f20ff451386e90a22480448494f3214f100449c490b87f20fec32484ae92130084924490791ea465c87f82a720e923d647a91eb214d23d615182b1222d23ae58a8516811725041fc802b003205c404584b5121211141fb83fb07fa) (q (ReplayFast.packedGroup 6 0x1d8495288e0874f0914120884712861574449891b11de03bc44383e7003e005c47c8089045e02040bf9417048a090c1d583a71d71224e47c837f048a09041c38393124e0fe44ac4887848a090c079932112550dae1b5839e8aa7246c16182ee84ff09fc4a680f30aa6181431488868aa709fc12185530581221e48d890112a608b445f427f921e221c122824301e64c8448d827f1255221e48d80250486005c4438901129a08b444989530c82360430294dd0581224e121913301e5221e4878245048603cc990892b12020f2c1219039048242ca079c0f3110e0a8412194ab21ca049c84e488792be03cc150824504860f5c8d683f712011cfe4a6823111f115e609382c081e7243c0798579188a161c2ca824312be25343ca87e105821cfc48d82c30cea0bba2bcc57901e62404495894d12be1e5438d82430fc20b04302895f1b3e0b945db88ee8fc3246c05c80db1a3a23ba39fc2e50c5915e60798579034a24aa2bcc0f3038231144af890f0fc223744a68579253e2234a114579848624ac4a6871b0f2a15e48ff873e8fc3224c4af9423129903ce079895e8aa7009400b94dc81e7091412183bb036203cc48042f9807a526a079c91b0486154c6db8927049a36541d1824107aa243c07982f905821f844438d7d1e75221e1ea82450482090c7ed8f571eaa3d7c44385ef014648b453487eb1e5628546b88f5c9fb7243c6bec5870b2a24d431680c305ca23ba443c24104863d5496a8f5e85f3243c15f8d95074609142c38241048640cc86290bb0fc2438c2f780a325aa29a49168fdb0fd64d6c50a90da81e7243c1ea8db70486249c302873905820be40798d7d05ca254c306893485f336541d18599048a00a41208243204642c485e85ab191642d402182f909d642da079c90f048618141608d95048203cc81a8c8b20561f84816848b12691f8600c85990b0e16542c78a1a81e700642f6890f0486181416080b91b2a0e8c2cc82450b0e1654120858f0b5603cc8638c8b217e28543f5922d25aa286c86040f39b2a251c2ad824504860eec0d083bd0e2e0e8c48d90d10a52221c3f081cd14d203cc1f288f8a1a31a24a5382f88aa7246c868824d0aa543466db89268aa709048688d95048a090c1dd81b10aa536de122824104860ef41dd877b1b6d47fe30284cea2bf481c90692b89237246c4a64cf585c212fa48dc91b19ea0b7c487891b19ea04ac16f82e312a6161c2ca89350c6218448af4cf5923633d4122801f0482005c0448e8f06fe23bc49d88f90466020495f87c30fae06740be817f124e211c4a151eb8bc2199a8cbc2410486465a8e1c8470a31465e8cb94c3055242e28dac1a525f1146e423851aa35b243c4af83cd1255465e12091918dbe530472d518184360b728afc2411d6d33d6083865519e921ee43d921ca16742cc1349100a2a3161c2ca81c6a26718a416082e5248d449e0ab91178102066a197d19920ea0cbc893510f848244260958eac9b2b06f46ca50a78c9e0b72410c22918be208444992b8a1330544a2b501f8caa40327fec50311b53fae16682e89f531c1c386878c9f4f02ac9c94f8b8cd619c4a7e4f6b8dce174278ac20d27d93c16a4b8ed50d123c6a72fc5ed006e32da71fc3cf15f13886116822b1351365612282430e5e0f0a6bec22b11dd33f611680c324cd32962a385410e461552633cc671dd2112c8c14c678892111c77949cd8b5a10224b0c79b285125763cd946a92ab05fc0ae946a92a3112c8a849499db6111c7714945889211348af49058dc624124a0c74f0c6924f63ce93728c13397c30449398efa1d52498c44d221124b6375837a92530b7c25f4923a3fe3e0248ed18109de464248cc77b0ea9244667e8fa9235a123c7ce490b939a465a484c7830a2124162638b0691fb126425f48f38f36232e11993d0918b3bf478284471e39218e0ab940290c30c141a7485d8c863c523e0c3cf26591d7693a888c8dc34c2445e43038d120c0a303c4b90986164e07e84ae8b0b069c99244df855e4fd21fec0c31231086610c878c87f719d417843f98dd60dda181c13b074a0c0c90992d487ef06c41dd41819196122c916953882ef15742ad84de8223003c42b847a81cb08e42d585eb28b20922045c2330c0e15a2015c6750c59009e2d482ad0c2e496c46740218ef61d4a00cc02b0042009c00c955312a21d74482822d0dc2044404589610302247401583f700320fe41fd85691116217c072894918ce24f407e84af0f12248c4a0854d02ee100480f40e592a21b843ae8905045a15a4446929f01ca1114088808b12c20fe41fd83fd272a25744968941042a38fc4918789095e0b9425c40e58eba24143708181123a009c2c983f700320fec1fe829b122216144a49395125a250449c80e504fe10040648f6a8b0b060448e87c1127a25443ae8905045a00ac0108027003215a4445885f0b091f064a8875d120a08b40888181123a12d44aa89390c82404a3aec9510222060448e875d127a12d44aa89390c821f0448886111aad1f0604589610222036c0c0875d127a03f41fc83fb095e1e243e0892d0f5a25244a884b512aa1e6c2b3888b10fe1e0c015801907fa250490e89450a22084c0ba8cf08f8308d401580270b2600649ee829b01b605d49a3475d87f6022c4b087ad1292044411a86e1088a060448e80270b26) (ReplayFast.packedGroup 6 0x1442795c78908d1202640489f8819b00ec0664c6395a62d8c6318b209ba7374c7958fa1054a442a795c2a705663db2767c53b04313b0e1dc829c8fef17b43fb45458e4e15126fbc3b9053d37ae39181be80b7027402d4dd39e8e423c156903c9b5f06d40164da38166121a432c865284536865fd946290b321647958fc29b1f040c16e4d8b859a3cb26bac06f00d608926b2c14d0d3610726b1cd8309d1338e2d6934c86630cc46714d23804605d2684c1d7044933be802901c974f02c411247018bc20e4c380468d868a4c122a1c485090617f42a1468b8b66093cab1868b0d1a335c317405780ae2e9a66ec057280d336602b8fda920b015c4824cd780ae40aa669c0571f15333602b8fa89983015c7674cb380ae37da64fc057225d326602b9252992f015cab84c8980ae47ba641c0571b41310e02b8da2986f015c7e44c2f80ae557a3d8c0570f61307e02b9546975f015c5d74c0f80ae3362606c0572759283602b8a0c980f015c7ee469380ae1a4a600c05729f92fce02b94ea97db015c6f54be980ae4db2581c05723d9227e02b889e8baf015c2eb4a0b80ae4f124a1c057287d051e02b8146926b015c4a148e780ae5022411c05723091e3602b93c68f0b015c97042db80ae0b6a3bbc05711cd1d6e02b92f68ac7015c64f456180ae1d6a234c0571269118602b92888843015c919424780ae1e32112c0570449087e02b8ba7087d084612681c280af35d402b41698396023e1578de480b749ac01d94a880af4bfc02b808f06fe1ddc3c2871480af015c02d826902d1015e5f9808f00ae064c4118b0300b5015e644815100ae1084621408f843e023c621821100ad087e607808f043e08460a88210843f023c02b8be8811f091c0478461181a10845f6856117e6087c60385630fe228541588469185d158e02185631076282ca2a456189ea13c461b8cb3183d091e600805b011e1184210824704ea3374226821f011e158c2b085190a961bdc38887331d863422210c421011d2c0e10f8cdd0b4611349868cef1966348c6848b031999317616682c09803334c6008c0f84ea016a581c5ad181d088e33e82228423084404744c98b161b4a10fcb030992087a581cc5d1a12374c19f8b031b1633040a0831d011e523c02b8c8298bb325c5818d6519ae0d1464c8141063a023c02b948f18b9325e581831d011e0d041a18ccd1912050402b948f188511c639c8cb6843f11c410f8daf1b1e0d04669448980460a7210fc4711606358c10f878502d2092c1bd920309112c0e18e8c9706520c9c047824700ae2c0c6214c9788e2325c1988d8f0992374a64bc31d1932023c02b8b0318b911c664b816906fe12241bf8785043e092c1bd8471192f325c684833719ad325e19d83331ba511c61bf920308e2333418f8cd6981f0cc46074489a196122464b83331931432e6698c89066a335a863c38d13d52636020898c910b0cc444250c580225452860c63f0f36199285ecb5b13da0e4457450bb82fe51aa85cc5910b0618c285bc5b50e6d42ce2da8630a163004492b509d8572340a829c4eb0d1e1c7c3aa5033a446103c008857f087d3666357873c942709cc1388d9891c3284c470502d85ea371c1348cd4971b1e549d54b07971a2722371c6e3160d40ae339951ea047004c9694fdb808a501a7afc6c90d82166a7aec141069605d2406c67f0b4e1ce42f686bb118248b4405880c9eaf2fec18d4f55818250c23a8c5490ea13d4e3c9860d28e53cfe3cd86669e774a7ca7d4ba780e22e9a719c1bd0e5e38ca796c0b50c020a6a795d07b0662412a75cc10500593aa606e80d70c6d38ae6c392f29c374ba417094ac984f309c2134de78e461d4a6dbc22d202536563c187750e29125e308849727fe1992482c5c729c921ee43d8904803300648774d7d80324a1a63ac0192559046600c81188e4f006439341bb803206ea625c01918e9311600c93ea976f00649f24aab80324ce2534c01929e9288e00c94f8943700649cc495f8032520a4acc01927e1193600c864c92a70064a32494d803251324a3c01925c5250e00c940a9277006498e475b80321d6a49ac019257924ae00c9294924f006495341ef803207ba073c01901cd244e00c920a8c6f006431b402d803200b22cdc0190b3500a679f8f52802f00a400b8174921f0914120839507f1240685c8ea91d2123e6423839e91df0bd4625822491c30bd467b826d199d086610b82188b1f08b42c748938462288a132c48d2a4103ce0798264910f08c42b447e1872a4e3a3b0c69722a907d601d81f48253118c094473f8b6238aa334c45320a5040e00c82c31236040a268c23109a1163e3ca8de68aa708a470d43a7845219a21aec7991e59067e1c9819e84ff0a8c53440f384e2432a046c1ad248900961c8835c803f154c01284b5074e007c120801709620234756402584fe03cc0128595090a1eb44a38935110e246c0d5893a8aa70e9c8878552874f0e9c093873f074e163c09591971225163e00c85990b1e161c2ca80f304fe0e9c11a873f22a21d842a48a1b002e487c689824104862aac487476183da07ac8fe8f9910aa1d6239fc3a705ca1cfc4a9827f01b6090c1608605123619046c0894c87571524a9943a791de03cc2a9827f12360b0c12183a7124e093417386290582253405c891b01de08cc08a87e10f7e)))) (q (q (ReplayFast.packedGroup 6 0xe342328d9c90bb08c442e8d3b1516222ca2a9373849609346c18a7c94ff29fc0cc5351a8164542443c88726e54b4e0b5816d0059221e1728299110e2a3a91bc217043206c49694887896e0b9414c8a8313aa4ffc544944d26a2221a4e7c9cf246d5156952935ca89b0dfc5de819b14fa05741ca8a6ea87f3a5c8188ee8a86b43fca17d42f20ee09c4779542f84e609dc74b541b82ba2a225fecbfd04ce333aa0bca93072627525f2cbe50491502e55586e71279502632286471ebe3652a03c24b04ba1d6e17a875aa807211c6a98b1481cb0fcc07253ff810e27529fec5330a95374e6e989eaa7e3460c774826f219d4fb6864826f1db14fae83a8ef104ea46529f4cf4d055241027b7c2af05463dba9f2d319145d4f466228c42a78f0f2c51753c5a7d23ab29cfc709273d4eee1db8149063543fe76b905d04ea452a879cf7920ba0a948794f8fa1fe3e3c1529074a76b16cc36653ad8e5e37c29d5c3eb122600b4112814906f94e8e8d682248a0314041a94b27870e2c9a833cee122e209d483345e7a54a48821acc5a306b2179a9cfcc9f1ebd4dae2108170a44309349ae51d9815655d28bfc59123b10a6633a82989e5301047945113975a444c1c789faa227444c57b46f18de21742889c39313b943a61f48224a1cb007c00c87529ed350d41589435054e4402764cea51ed23b2284fd0f320ba0a9c8a64e91a13e3a441558e96a13f0a9c1588ebca08b0c74368504392260e7a7e4d3a31d393d468728f5105520abc8224f898afe162c3664f6985463bd2793cf011e4e13bc78c4e4d872629326e9c3931695355687d82a32299345e37a8518962717fc1234a0f9cc23a541598ee48c130abc7c243a985620acc7bc4299824e0a649b983a9096e12d4095811d0cde04b43d08b031626182487294750e4a2b9c1e28b2c8c131e845818b130c121bac1f58f3d1ed2112c6e98e9b1f92084c507837c962718241ca8b1285334dcc1d487a1096e0a84171811d0cde04b458185ff053243a428b43a9824e0ea21dcd17f1a2d0ea61dc83a902560e5c5f9c60916272c4c66f43b9896e12d41dc83a905c604ac3048e4d04ba096c6888589003612145a18d1304ea3cf47b44b1384ee09c47b48f4f055a410a1d4d3730f420a84171812b0cde04b41d4870b17e6091c589936c97e70a842ff936d05361b7e00d825a8a771b7ca6043b9a6e612dc25a83b902560474337812d0c123e249ab953506aa14ec2258bf28a7714ec63b8cf7054a355229dd1970a2e103c911875f0b06005484f850709d614ec112509f9f5a427c15291129f134dac74d8e4c97e740cc6e943b9a6e61e8425b84b505420b8c095811d0cde04b41dc936b24424d5ca9a83e906aa0d4c1da919687733e241f48fc907722fcc666919722093f2602b8fc904494e669548cf0a2ff123c8bf50d5a1aa3bd4137919aa71f15346f38554a6e712dc28f50e987d6062c37a82250772091a688c25d1a22096a66fccdf26e60ab487453739e820a9c7b3536d9d5a3adc15882b50dbe396a1d4ce8f11c24d4c1d483b92529488614c82970b0248829a9ce8f11c24d4a9b5c6ad1a4e0acc73353538eb609729a6c581081d4ce60c586f5060a0df2996cb2f079a2d7203ac07518893e2614c82970b123e22992c79f0ea54c766008a0b06a54c661e883d3149d4c3634c8350a613187c31280e7250d4c16374818ca5ff1bcc1bc52f9809e538a97bc6030b354bce058829c97b31e5c38147918f321e445ec52e7815612ba910c01324411ca61f4824708c3118439452e18ef64b82971d15b1dca11248b052e18c061bca969cc9f0e614af62d986cf0c5d46b600d91aca55b495446d52a78d264bc294acd7504b5079e11a81e697db1d6c5f652898a863e62943c6f3048d3e561ca8f5f0e29399e7ca8e67089a4ed293ac6eb072a24f2933c79d1605495e3ad82609f2b3e547cd844b1cc9494e1b48246a48f08dc1cf83670449491667784f5236d48ce0a7802c8e531ca42cd521d8dda1bc42cd52138b220a72905c51f220a145a3a0c2310e810e2e590838b170547662c18634a02308c44bd500b80323652785c7271e153ebe27884f51f5d40063498f39828e4bc2799cf2f1e7213bc7994f37a3b24042798cf2f1e6e122c7984e83a2ae13d48ba4e819d02401c744844920153a06740844d088e3a0a740ce8108964002379c6f30dde166a903c29d0b220c6a8ffcc1f003147be2fe8246a3db1c243878246a35b008c0c651978e161c4c123438b871627da763cc9f0c5e1e248974ec194960f2c59b4da789424aa26bfc3e1180a11346e34d279afe349c78084471e1124c66d38ec712623b02763c44708923b1a8c3c6350e3e166a8beca690e29260e06480c5130541ee633907b22f946164cd83cd135d455664f8c890c694546877877b127944ce39290ee8e0b1734382512fa07a18ba704c0a71c11443e283910b994a1532877c6c721c71e743a950db84c231144898224a1a31dec3b887149fb73f6c51f50cb83c2076c112508f913e4a142a54eab9d560e82681c04d1a0525062d98940a0f7461c2268eea9fdb453c1a28feca07b29a4234502b8e92300280ec967200b12bc25f4fdd809a03827edc3d716993f26285843c9f530cf483d4fa1980e03827c5c75b04c53db605580e09e8f048c08d822498374b9c60d4f2d8c6e) (q (ReplayFast.packedGroup 6 0x52fe1a894bf06a957960b58560a8df16a4a378408aba300442204b07960e27f252ac01d2ba126d63068d26930b26d406480c5130926d652a80c113691cc62ff8730abc71d6c25b55e184c20b722e5ce9b0b95577e31f8d5cabbb094c17352458ef61b9492255dbabb6398214ac29505b9576e7c182751e8152be32a9219020e52ba9b1d0692062456254dcaa3153634f49b19366977743a411245cb9b0610ec5dd85cb06f5576632a95d4abaf070c07155d5820e0b7272ec72d0b3535566aa8e5d04ee09ac7b055d3859a0b9a7abcf57069d332e1668ccaaba3006c0df8d74ab9f1d5431955cd85560ac481b55b78b4616a48bb4d559f0639841378f588c13355483543a9875256dc304906a9ab7356c5ac55cb855240da091d45f0635046e08d81230841478e17891e305cd57265fd93e70a991f26040822f0f91478e08e82dc875356dc1d491e28d7b049c79e46b78d7a15d435b55c79726093a7e8c2d11fa11b86370866287030e044ee838715c126264e9808113112eb64a382e694032eb4500838f13bd57161f682e6ab87021cae0c5e31dc556fe74a8ed705623b92adec7a105e13fb67f6905cab77517c18c5595ab2a29baadccbfb251d56de7bc905d05664532adacc2f0636160c94c552d844a051ca9655b3a1221784a3a52fba5f62d72a3aca4d16720f3c5c542e9a8ea2bb2173c2e703860ba261fc2f5187e09a463b505b8dd6251c82d4b938b222e4aad8cb4b0bc22d22461ca4511862dca68fcd1f05813d967b29026ab5f4c74280548d966a0f245c24f97838654543164f659fae3e5c7b25027a04e52327b2cf651fad56b602381df03b233727f8c77d05b93d465b885e116dd3cf679e8f509f2f3fc47cb4a2b8c8218fc515505bab3611a24e5c15f02ba272a1eac3d515d1216682d885887ab2d741ea8a40ab573fa483b55a98e921d0c94342b781920ada6ccc2131b31569e2fa8810ab4b011481180e0ab470cfc50a52e18f064b82ad0d5550a31567e18c8aaf14194d2e020934aa8bf0514a2f4ec19d822a42aced4f70c6544860e195390c65400e21081749e6f3fd4834832d22413cc67988f37091e1244801462f8b66327c3a1862eab3709547b551efa3de2ba2accc5f9090151cea398b149da330c42c88ed0a1d33b3ca0546858bc64fca2a8c3eb12261a1411281ad0aa12f160a4814521d20c525c8cbc51721565e2fc84868d9f30f43a786ceab2b0e344ea4381871a0e044f355938f3a1c5257ecafd236547be1c689ec8bf317e48f755918bf217f48cb44e78a5a139aac7c6cf2a81563611a9346a18f431c573558baac6550216dcc1f1a6e0b6aac4d267072d561e5819256ab0b0f5c57c55838d8a11a2ac0c5ff0bf647b2abfc38d13e155ee1f586eb193d2fe62bf8bf8aaef290c9e48a28aae318ac8be4f2f80863cbaab2c5e50bc62e1a57ecafd23c151de3ce917c99d31284a3b8ce88eab1e743aa528787d64a1aa42c3052909557ea9f805eaaa706ec2a655478c461bcca9cc789191154b629884eaaa4349543fe8b14aa3f35bc5c3551b94fa0e1c4ea52bb8bfe4aec14e4f29807a3ca2797c03b007e3cbaa8ac7890ba211a2a82c1b1236d53f602f953f295953ee3c1877d0d3a1932a7cc93d28d14e7e387939e9727160c3174b91972617845c854f78b661d2464f8630a9eb4b2c3ad54f38afe546a9ddc5912a094c0600a9300a2532d6c2f08b589fd344a419f83271fd144a6894832d1ff53d3684a9083091a3d3298cc3412061366610581e482d30cfc0b4480d86562032696c3d51b31312e1188d2c804f12440134b01803e312a53ccb0114f129ae98c8a6a9eaf1a447ab4c75803e31d2442c4f511091e463cb87908d331a649dd54eb8a5a160424380230b0613aaa72c01f0b351d6e125875a99270d14649411187e60442a71c7930cc1117e01b845ea8a71e5ca2954dd87aa55fa013c5ed004d06d60da94f689a31e6426853678f2e4d9a0c0c5a90301320e1f58c82a5cb0fcc9724959848a25624a6ce31129953661c989aca9870cfc1a08ff6a48b007c922527fa4fe27b2a41d483170953061a0832b20a952d64fb838d15e552ae1c689fca64f49043ca8b8aa5ff0de4718891286eb4bfc12083748927124c993856ea95320cc20454a7945e0e3c52654978036097aa47c9f707262e0aa41caf307aa2922a3acb7307aa2912a39c69b1b0e4a8a50dce31143551c655e8ae315e206ac575439187222dc2a37d25b0c290f0e14783c2a8cb122c8b1545f82920892a2cc01f12a5515e76c84911dc951565248af3078e2cd2a26c7591bce153297bc23b263948f691e8af69c7f38fc57152bb876a0d4a766d2bb1d99491649d92f680b7123c02d4f13846227b258bcac7049a2c5a734cf131cd2122c7384f138922123478951b781620a7a8d7ccc906a533be8db9245235e33baa05c147192d4c8e3ca93231bf51d763ca875d0add4dce9a793149bc33784549523785e6317a90ec41b2401384e90e82469a77346c5374a6b9c262a522c7c3cf0b1d273e3cf8756910f02cc241485d8e520c6a25bcd7504bd12d634783528837035406c802c85cb06cc91b42e38a5e152a14cc7252649070e14c82e5003e0b8c44384b5096e19d4093867713aa29ac5418a87150a2a3c42e8231139e1e643ca841b15262a545459351220a4dcc53795350386) (ReplayFast.packedGroup 6 0x13dc50a8ea121165224852482b90521fbc415883b088a07b41a3884707d60c740a891f905420b7c3c49533046a354c8fe8b15282613143c78567111e21dc27b873f142a3a847a688ce95bf0afc0e6920105760b949ee81ed0c561a645cf8b3515be1c4c38587551b364cc46e8871f140a2c845bc930710f614445ba4adf97020e845c183470bc2445489f83a527d524a62f0866287b746cc7d8848d239507361728699173e0aec4948b9f057e07341ca8dd127d6024c4b58361228258b480c41cd973e0e846f5851903160b9415d83a1266e0c7428f83eb15be41843998699173e0afc150860502a248941a39625108e0b7c2598d5300fa4fac58a8569098a0474096888f111a089443b929f034213dc0e68b591b122d3a0e6cf4d142a1fbc41483df07b60734246910c95bf2b7c1728699173e0aec30289f714922e040ac8d9b0742146428f8b83266e46f47e69225068e589442382df0966092c401cad310062d8a7e6ceb51f9a3f641338e869b370e54a2d4afd8bc24a4a56fc2e50d322e7c15d8929872e0e7cb1087130e161d541a987810e46489486295971ba21b5c12d921912510b968a18adf07d60afc57e91f903da4eec34c801f0576366c1ca816b02da0d1c28c851f0f460fdc37a884705ca327c177862d04a60b540168c45048e02dc7a892c89b374d0c0f6815106fe0e847f8832f13ba2be46cd8cc515de021c2898ae6a2872b7c34c8b9f28b60e548a142e5a7760b7ca9984b32a9e0b928a1cb8517022e0c2f094949fe347e40f683612286148c11a93e71fe20bbaa2dcaf32c46374256fcafd0d322e7c15d8397073e58845fc82bb2c524d0c3858713057e07b40a893bb17f218141bf8dd104962b7c16f82d505ca07ac113856f111e224440b88b92c6227e44f3945b25fa27cc28989eaac6315bc44787d7198a0664040817d133158a61fb89f7166a37449f58adf05be26a40408ed3074a3b1257ec2bb173e1a645fc963107d60afc57e83950a32147c3d18dd11d6a431412f82df05aa0b4c11b962895fb2bf46e85631872e58841a990c504c23742b17c1b30a812bf61cb809306c22bf442c962d92d628bc98982751f9958ae8e1839eac53115ca0954538bc2514ab12c8470316007c31586230de60fac177823704aa0b4c6be8421044a3c2c0df4deb9d6a374234cc6990a3e1114b12831d054237aa7a8c47f097d37ae7a891b327ea429234cd625173e0dfc1ca87130d321d5415f8deb03da054458ecb6d163a237c4f84fb9a3f2007c7b582dd2c1a0bbca998c45086212e26f5c723057637447dc8353244a5534b1382df025a37aab13c2ef2c3612fa7dcc7812666007412d82df05a608dca2f4699ac4a0e545cf82bf06fe2fe47dc839506a607b46e894c515be35b416f82d505a608dc8cb869904493ee60a889f116da4d0c7dc946aac4b2e7c1cb8dd115da588e1b0832ea1bb576425f5089888a130a781d0891e06099c86e5621868e3684677561f9aa6097494a8e250b9a084c10a90e90a21450e8569143012633ba856d0ad28c5450e0f692eb0a4542b65fd92a2a06b41ec76a86ac865f45041974ea79d4e42b413790349dab0c9c1a0914304ea3b52a60c0c302254506a6090a9064e4502b0ec77b0f061e1c7094da38bea368a5e2cbc5062d586eaec86d7243136866d094b2896b518c25a84eaac3302d41da829eac2f396c13b8f4ea39f123424891cea827062c37a8bbb1629504612582f503c2076c6ba91a68bfb17f494d532b96ce0e4c4f7525b83ba3e828d3c1e103b632ca817d25b0c2d37ae12e875b0e4a092c17a825d04b64a543ad801b003a37aa80ac27104ee4292745d02f2656405427790069a93352474591a7089646ea761c0b11d8512262ff83b5091230ba7d7c5eb29a93e7639385469ee336745424f339e663ebc7b88f9ca75b1c8c2a6512ba8222902186cbfb061a18640de953f06164eb2512ccef1689264e4c980c314493d561198f549fc30b9c33782dc94a311f4379433d8f3e1552192ca51067a0c947f04a519ffe0c8c895478d8f1a579c5284fdba9661cbca314e5d8c261aea6c6c0e70ea5087e02b8225043e04040164ccf999e36325d3c0ad174d29463c68e5c8cf319e45284ae59a4e399c248941293070fa4a339598887b10ec21e858915c925467ed8a82929325444a289488cf3260c33c56158a0a3262b09cd2712620a9c35656118c8a227a805c4a5044935869788fee999f333c1938d608c8b007c32286472015583e8689324ac1b10bc21985168e630ed4398560baa7e152a9bfc88b04fa4dfa922c6e724893b267488ec8a4bb17e4947418983124972602cc0518661ce4615530da61a52fab04c5ed29a9581e2488efca5cf0294973525d820a4972741ce831fe52c4ea458b130d71515ea2b8e6092a345644a88ed892cb17b44b2525ba4b6101ab02c47f016d02be0578224a2e7455c7c0849122e545b68ad84ef22d94f569f38bfb27a9580e9768bfb110d58062e887289fbf0cac1a18fdeabff4cb454255fd879a2cc2a32d17328ca455aae6c77b0ba1427e00f87290ef64f9a304c6092b9a427aafdc3d316b957e600d9574abef4564afaced904ea417aaf9c2e11aa557c671391e6abdf037406b8a1aabdb0fe41c054d58b56535412455eb9dce0d1473e55e993e20e4c5b854d9a9b225eaaf3c2910b35))) (q (ReplayFast.packedGroup 6 0x1dd449c46b1a8be30ba29dc773123105a629d871102d11a969388c388a770e840b494cd0b66007c311853b0f1256a41cf468588661bc22d7c26721b114ee00f82bb0e861b0c3a48f1709ef1d6c6be42219022402a0b4c22102d20e5a201c9cd0b5a50f2181cead1daa3a9c19582fba0ae40941378e92847b0fac1698367039905a60b482df047a130a0e6c1df03b208920b4c23d044207345cf82bb057e130c09685170972130c1f5801f03161bd42b2886d0c56188c64490c30c9a2c5485684e10a9a07640b4885915cd08f611e82df07d60734342870b08ae12fc32a9219232e32249fe423d844207345cf82bb057e0a8434286f70e261c2c289957b047a2bb417783eb023a12cc0968b510a763ab417d83030a962fec27b4303a7ba152426f42fb812615542a6885919122fec55795ba847b0bbc08583eb06fe115c08e84b3025a27cc0e0853b1d5a446c11e934f0c5a152c43693bb02a223bc2ce8bfb044a3ce4add807d05ca05ec8238fcf1bd508f68c88ead03820fac00f873327ba15246448c0d1872195c557873f0b7656ec47793ab005e0bec76a903b1f923a9c11e809b07e617bc35886a5275e032a17dcead15d20bec2018f030b5e0c0a29dc3eb06ce089443687470a7527ce04985551912195c55785c91e721cfa477c0131a451cfe7eb8efb04ce409a342c221074114ee644875b0cad137e5b58acd166606ac5af422189be08843028b4516da1a145b744df839a137c29d873f05de0fb45fc801f0576115c78b84bf0a9634dc90c8bfb1e4246bca58473f8a76137c0e682bb0a920bbc22b8f17097e3d3490c87050036553229dc4df039a0aec29d870b0aaa3d3478b453b9b0e137c17781cd0c56188c3a3874d1981137e11081cd06fe137c29d81511da60e5458e453b857e08d4046801f269e33c43a687890a02085cad744df8442073416f8445063a2e7c00f82bb057e0a8429d83950e16155431586232a723e5c17a83e1047640b451684df0396321229dc01f073e1554280c3eb0c56551a17dc73f0a7508861108be10e260e540e68b9f05760bec1a98da11df63a2c1378f0b1fad0bee1108be1057e0aec5cf81cd072a0bec47793bb17f2140417783ed003e3c8469b95d90971140600f82df046a2edc12e808d0a0207640b684b90a2e152c0c49605005923be6c3822197c21c2c17d8395039a2e7c00f82bb057e3d344778347044207042a481d902d605b4511851713e60bbc1f695d91e4230e405b863693e73d3400f82bb057e0a8408582df2a720bd425c8189005a02dc25089f3162d23be7a683531b423d92110c7470c4618ac3858713003e0d1c912822105de307c6be8d9b0a2d08863a387892a720864110821d0972145c2a688ef23725052477c4af0a06329217dcbe10a261c4c17d8395039a2e7c15d82bf06fe15549dd854b10da3c2c78b934f068e4bd400f8fcd0b3a077c51181c127760c7415d82bf0542042c2598ebf00fa02548d6923511de30fc6f28cf704de2fba75fc16b02a2070418e801f054237c46f5878102f63c826f5cdeb0a762d5c82389ec9bd73ab479183031bca2aec6f5809b04ce3afa29dc53b09de3d2229dcec51e0a123429d4f059e1a099c86f44039d5a100c781830315763c12181d07f20764204181904c9e0b37ac7dc82671e09100e2018f499e923a9c2468de501364442201c40309de3b147dc8f050cfe09d489e4ec59d8a12347a54fcd97f252c47ce4f0b8576152c5fd8bf9072a007c1258d3704c20bd4785801d2b6a0d4a7dcc5af297a092217dc1cd17c218ac3118b9f05760afc1508513003e29a47a6879d05f63c5c0118747023a1e242598219016e30e42738549244a3d927cbca691e9a489417dc4571e2e29a4222831d02163e5c25983e105f630fc03e8fb91c2e339413a8c149f730274246845f20622fba790c1df1e413c2e2aa886d03be3c2a7a6c24b05ea54e464482d505dd3c860ec8f0b944608920b4ce671a9224c4356907b1d02130c2d7809b021605a228dc51b073d366e785854c97c307346cd8ed317c20e7c75a82bf05764dcc78bd0dd05dd3b4e00f81df03b20e7c1f58a2329b60892511cbb714460bba762d09309de426a6f5d0bf219e435c81f90b49b3707345f085549b0f15540e64be1839a18ac31187470e9a2f841778cc1803e0e7c94382d5128e0c248e14be1803e1e24943839e963f08941db95ba960f1c8c9484adf91864faa4ffd4f504bd27ce81a8e670d5a3524498809b0b5e37924f3c69325e924be78b8ed31de23b141818f0e923b3c844978275123924be85489ff210524768f091b309de4752415c91d23311bb658380870102267234cd61b05dd1a5e9218be089ef524c5b9432f85ba0bba172d48d15e5089e5fd9463077a0eec34b8d86839b2b7c15f81cd03da054490082bb05ca4f743158699003e18141bf82270e261c2c3aa93310efa1c7c0739307065e0e5c0b68fb90dae144427b88df163e411a27bc9e713d227d443d89f2865f0e547f8832f22722bd44978abc844f2b7c0e681c105ca1ccc34c8b9f05420e841cf85190a3e0c7411383df27d5089e15f81ed068e211c27e801f0c56188c37983eb02da05ac18e815123f248045cf82bb0542209441487a70fde20ac177825304aa0b540168c451afa039c05b8cc10dda1a74113878f098a140c2b7888f10ee) (q (ReplayFast.packedGroup 6 0x52fa127c2e9049e2c2c127911305d219b437985b3057e1b3cac786d305de1a3c3488ccf1e6e195489486a508ba248a379c5b311061b4c368862922260bbc3798cce8cdb0ba41278b0b222619b2585c6290da119b657b82e90b660afc15086cf2b1e1b4c17783ed0e9211143478c010caa1a9422e8b0a849f0ba43868707214a18a4336824f2153238460050a5803e562c17786230e8647fa174c67505d11e468458d2923e20fa450542e98f22007c174902b8c4618aca3b42e9a056429415f81ed0576117423182e8a14b40ac3c882bb1ae24eec04990a50a4647c4441851325ea247457650a5a1a24f9a815d3bb17f20bbc3c882bb0a962fdc28982ef07da118c22b8f1708ba12fc16992191a8e40ac13083811ada422c5768d231fdd40ae8688d950aaa0fb4581878f20563ea484dcfb915d940ae0a881cd0a4605ec8f88af3132a159c44787d704662774040819682e7489491381732a99333e3488ccf20554236a6695410e1a1c1c64f42e9a7d6024c174504d8c461d34ab84f9587d64132487c90f1f292c6e58d8b66a11750ec7d444f7848213da841c6192c050eae0d983aa8ca7194cacd4ce988b233a202dc2b300b52036155880ca0171e6c9af4d1ba016346a342c6510d090a56300961881ff03fc14a508181b65632763c1c31d8d41fe12090daa0eb036c9b950578426443a3efc22b0fbd309e1f88c26a09b1e7c9844f958dd63e5281fc79d21c940ee00f9350a06b18ec31e87e889133f442444be197c2160c97a4d299f5234a48f84f8f8726445a7a8cf5127d23e3a813c09b29364b7c14250259f0e453c15490fca03f31140f54a3d87a20f1451e500b878a0f4c59d500594920f445474dab9b562a427ffd12b15093fc687982af2b95264606189909fb30bfc07193dd0635122624482469f733a2c81382751df51396a3184e509d6211c16981469edf115c90c4149862e0c540a492ec9b472b8c9e38a6e815f368c057954c9ecb012c17f817485af0b5c1784f519ede3e3a16bcf2305ad01d68fc920100ea07aa377c58b0dde39e2596c4ef20510b5e16b8f511eca1e440b6801f05764f741a882ef165a52fca59858b18a6589c61c954d0caa3f627a8d3bb1eca1e4416b816b02da0aec15f8fb905de3fc47a894b09fe348048fc801f1e4200b47f893b9297d3fc61a883052c4d3d462c09201277653441a887a317f205b48fe8ff1297e3ffca10837b04a63d444a64fff98724b2432a95d506de091a7f8c30527ce2fec9ea877d2a9a3f667f895d49f730aec9dd879129a23d9416b816b02da152c5fd94bf05de040ca6d81cc9ecb0d543c8cf230f21158612582f50ac12c2e4918aff0bc24d8a3c8cfb905de0fb415f82bb1616444c3c893bb17f20b5c7ec85231fda2ba46b88fff036640147b28f16a00b077cad68e8f1aea09827ffcbf90a96248c78b954d1fe3006c1304feda4aa14627ecc2bf05764f9c5fd877d0a9647e416e8f65a622419a585cfb927761e448f88d2922260bbc15d93bb23e2532c16b91f1097e3c5c083836d039a3d923c8cfb905de444c16b82bf1f522bdc3c88fa90c0a3f647f68b0b05ca528a7f6caf528a6159a7ecc1ed17ee152a6cdcabd1b362bca7d4cfd91e9a3fb47d48fc29fdb0cdc19a8fd29fb33fb4a61906d06863f027dccf2305de444c3158623003e118c8338fb90a313f5e3b9961c9f2f08cc4ca4eb9923a3ae480a9066965b0c1c1848f9685af3c8c16b8355165a0afc2aa846320ce529c80a9312965b118c16b82ef05763c8c3029061097e041c32a8bdb165a2fec6d192ec965b0d54a1a945523824b0c44888b90cc617845964fb987da1d343a38e130de70b5474742d781260bbc79183510c0a0b5c18286f30aaa3ee47e6cb9f20cd3ee6a47951f29b24f6cad9827320e90b5e1f68f2306a2050416b8bf90f4656d41448fb885af3c8c1a8814126660aec16b86f11f9a2fdc97692c72a9a08545ed4fcda97e162c7dcd0c51f710b5e0a09333046e0fb43a695c90a3248946178fcd05ae407c88782249f9b55acb134fb984c23c5a7cbc62b1afa251c12a82bb1b1d3d968fa91489e9b0ce4199833b1ffd0c96192908c9e0b1e5c32f46f39e4618ac311801f0de60aec91c8d7d05de251c12a918106f50c4ea2f8312809301247e4805d1e093d269c68168809f005402793349e4739cc2614f21835e02da739c45d02d1396672d8e59068a39ca647cf21098527ce36b921913e52b865718af115c221ec5774be1991e06cc5f04f2188a64012785cad927922da2781d317095d2eee283850517753b56034845917512ebe5d781e49da705b431b81cc9d9b08542574ec58ece360275fc54b03d53ae677e93f51d413a4e0b693d09c7f07ac97591b69bd700dc0208e749bcb54e43a6961c9b3722fc57a4d8782fe411a691c1cd218933069dd8bf90b66548c94c84ae990b035c06e802c89ef1d0c3a486c309ed30fe12582f52bc9307e1b094c88237479c08d95f0981b51c45744be1a5ea323c2c5854485d30ba449c822719dd2f6eaad84be9667085410681e4965b48f45264b1f91de05d4489814106f92c765fd8a7b090d2c5e1b18365163e08641124a2d969a2cb41e78a3e945741dc9fa9182927324e4766956093e7354c12d8e2500d612ba49cce3f2ac124665158d8090231e443ca879b17b51cfe0808eb88de3) (ReplayFast.packedGroup 6 0x96c1bc88ef1b3107a6b07879f05c207a43a292672473501c919cb9f1d1d07a61708a6d27ae1ddc44f81e9244f07b416088ef053d07a63cf93d7003e29b423487770eae1afc94b928f01ba035c0f484630c4107a644f84b9244e28144f984af25fe0854106852303d1489e0e18e8f29ce174247ac8f51215484e20792230afe57427f3caf716e205744fd4fe39fce122c7f14bb18aba156c5d8520d824e07b254ec04502422fa22fdcf39044901d600f8074827b04f47a34297853a0a5c2c485fb07da11a23c5c7830f161bc4a7b944892c7526c9e989629323264454e52078dea0e7a8ffca8f16ae032452451f9824e0fea8fac3710d61479e60084c2a24705b40284bc5842a06c48914b17962e2f124b4c5830afe25a2111c3f5044547860d393688483092c17a82412b0547565819304a1af14bca05446788ce4dda5c6c79521ae2e328e7c89103fe4dd28a1d3a921af07fca1450798f26183495a4f638f364d949b34a9f8bea41e2174c1c3154a276454f82e915452a9e3288d131a1e099c15782b11ec5046e0f1811a9537070c5538aa515362762143c5ed050d430eaf69112976b00f45da93be9e533cbc7944f13871a511270ecf1316ad31a60e18b8085db38741768c689e5b1ba479644bba41a044a25cc4b9038612ea815c1270985358e6b18da09d9b142c8614b1d80c604221ddcb1d1d9a0eea7b9c67509852fb690c84af042a083410d8f7317d9053e10a814e9f871a143934fa386d2097272bc67502d1376e16f8df719e1356e6ad861320550d966ba8704816302c411a812719e247346cc81b3073e0d4c25a83651103147c72b85188e3b33c443681ec8a53070c2948567165e2d547d1888a8a532ee45df8fc3167a1c742948881116902c605882e7073e376c3ac801f01f6049c1a9836106c604b411290d70a3d333e2488cce9e4b142c28e4ddb86a6007c05881c3073e1e8c75a8309060a0d8c1b28f2505ce0474096822508ba16e44a38dda9e4b0d4c1828eb503861e8c25c80fd223204b41128ddba3c6091c2ff92f28163376c0939143073e0474096835306c20d8c1b282c100a2089405884571e49450e22e8ddb873e049c6ed801f06a63ad4160805106c60d9408e812d044a02c479291432755376e1a982df024e0b0408e812d073e376c1b18225269a46da8e1c65104ea344a8e0c1c31b36368e6d18af2879736241e551b9846a07ac0b5816d227946be76083cb1b1250e28d2c76b0fa146662858516a30316d40b450c380e20632815c6111711368e11889dc986f366461b8d9912852cc61b190c304490f2e5438a4307962cc251eca3d2056368a8a1c1c308ae12e40c4851c9e73141c79c473194161cc41234a5194a24b828a0ce2d1e2d44fea1b960aa27b51640e64f5f9e7a216453740ff8586246c7b580ff1ebd448e97982dc877f37cc1df8c369d4f343c1998d9c9a73075452b827504de34e47534e69920a1102539c01f0b723632495ca131a2519467348a728a7b4c6c5ec42198e1a1c1c64f892b211a19443a18ccc8167128c059853d043141363a7904ca22f1c9487150dd8e261c2c2579197016643726fbc0b1043217fc6fb4ca589c6329288ac4011df94446aaa9254a21f11749d3510d8e961d1410c50f394d6216487950fda28e453c2779144a1e74c846d14f25a34a3c92209c5b7082543962a3877d0cd9437e15a8e96a0cf02cc24246218c42419a29ec53d090d13262bf84c8a1bb14f4acb50dba8e6495286bc45d08ae01448d29552876702c4a2f83b3240d433e16a9252a18702c41d992132b7542fe2db8c129faf3f5c28850bb9b3a2ba2792cf25275542d6ad58a2a9c870cfc9fa4d4b9c864aca536c779281d1fde24587f694d729ac5368a6e854b1ab449882a51ccd0cee4a486ad06763522443cfe91a9656aa29ac535110d42968e7848f235540ae54083c71441244668789110682344a80ac8d31261404646d82dd2bb2448a687c3b91a1d1ebe2d687ae9ff73ec48ef8491236518be3bd87710c5d28f651e8da29f872f049b38ba48a7f519c974829d0e5614fa7d0d5652b6108465b18b2104222b4a7cbc2b51e9d332e79e8ccb26d90ade30982b69eb71e043a947358cb61cd2791cf23045e26a20a7c21b029e1cfa79bc365113d3c8e53389f69e2f1d4cae68d8c999f333c7c84eb9917649cca7f4a7589163f22539cf011df2123c7324a7181c607847d04a6dab0a4f92533c233202106ae5398a7114ce29d40d58a6c9be3152c43686fb0a0637c2750c0e30096496a6d7c5430a8133f61278632999f398c1378f5a814b02940844c01849e0fea5e5c5590aba157c5e54b0b8c9645ba4a6c25912992b7e622923294f73e5c5794a239f1252e47ce46f399fa07ec94046cf877629ec6d740ad853e46dc05693a28ce708cc249466d848e174439344f79ff609d47e142e98f3642ea127c24f0cea3c8a127c6750cda0ba412782bb299a13dc78b466d8cea093c17486c705de0fb48464621a02a3c741398ea085d30ba433a82d685d3007c81582e90ce6189c310917c85d30aec127835106aa0bbc6ca90d11ae2007c5fc93bb05d219b4182942b27ce085486295e08cdb0d441aa851309d219b4981891d15bd19b61a8835505de144c2748d95063a0a84222801f14460b749888eb885d30d441aa855510da572451181df1046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c15c8529008609d465b85ed08c63aea294c463206e397c74a448381b6096410e8dcb0a510e4608c80db05b20874adb82591b96452c1c88ff5090614a622280190985120e1508cbd107a1fccad190688723078c8b8411985b20874adb82a10e66070408c8f83007a0e448b2896321f2259c8b84119843a0b0416c821d2b6e0a8439981c10906186c456883b0d6a04641c88b9f1cc1120e2f5811982320b644b3906304ea2e7c76e411985b2096400f81ed22c602d402f925118a604643104391813a1fe49e993be83430e443c7821d0042564c94682d904b2372c28f8c39046a036c2598b91090636743bc8d99210233c40d08881098a14a23bccc3901b6087494680212b26146412c823517222f6c1c887790eb207645d78225110203ec9419307286e347a5d7d251175e30f616f825b1d1d30e610e80212b26146428f83910f3e1d64716801f08ae30e4440821b1d5240741604c3987221e7c12c82d9043a0084ac9851917b612fc2839283286e30e461e8cdd864a31d67ef90af1fed30f612c83910f3e0b6410e87590042564c3c787790a32141c57b8c3d0172432c074899518f62bca61ecdcb15d2382c57a4c39843a4a343ac88ef03c6376c98381071a3d2ebe00f82130416086c7548bae97b7087401095930a3e14649468a6d88ae44423a9cd831aa64b5a1c8c21d0042564c1c887530e4a096428f851908ae4b5a1c8c21d0ea61c84392928d05b209646e58391046a036c5c884871b3a29b25c8c8ef26150e4610e875307220b843908725043a0b6412c8dcb21162e4485d8cf508ae40aa1c8c21d04b20e425c8d28d0eb2259c94782c08723372c1c84a6da1162ba216cc2d904b20e02513cbdb098510c6390939a85b309648898259043a007c3ce86eb0e2a1b1435f82d90e4a1c843a280e7144e095421888ef0a464bfc06e9226944f1bacaf79201125910c66e593150723006417742d98f3a1bac38a86bf0d8a08741f58259003e091c49d89470c9a0e4416c93dd086232c450e801d22dd10de06d91a688630db416080dd01ae4bfa1c8c6eb07d657bc49682130416086c5d78e8e851b27c41c88aec84b309641a7828d0a92096410e91511b960d54361874b0e8a10c45368437017202845c8443784b210dc1aa86c3051a1d2c3a2821d22a215242188a6d144e147c222831d1b960a8416089671b3a4d8c818846327d92e4606d80dd03b6078466e8e8e94db531492b9407003a50b418d44318a320fac2184a278a322364a3f8430886f0a342a4946304b208748a8831d1b96070421b90871f82417c8328375026e289c9a54a3b803e3aa46cc4437851a152412c821d22a22364a3f83550e961d1428c8431ab42360c37a8d5318ea091a1bacfc120be13c4832428d84b208748d493d722a20a343cf9297069e518c440428d84b20d3c98a821d0eb21b0c78a91a903da51249eb9151051a0534440428d81ba007c06b802d05720cbc17793dd04a60c6a12cc21d003e05ac12c8a6d051a035c61f81dd03ae24d4747428d843a09643ac93d724021b2c361816b02da454414683ab223e2202146c21d058251249eb801f06ea0bbc14582cd051a00b42cd85d1086210dc2604375843a4804536944927ae1e7c94b8c97110109660ef81d902da08748a8825920fa0b8451d8b9f1d1e092caf982f5238e4a5212cc21d22a2147c231821d22a2147c12c821d22a2078c28f845706ea2bc64b382c08d2b27ec2f089f886eb33d4177425983be07642a4821d22a20b7c22b851922222bc494a8e8e843b096410e936084b318a410e84c3043a18a46e58169003e0dd410e801f046a036c12c869502da12e43148dcb02d21e245db86232a66407c8fe84af00e63a3a34ac21d01b618a46e581690c4618ac00f86952a66085c8fe84b917220864a3b4b91a226248c5c891708d2b08743148dcb02d2007c1bad04d0a3d096610e86291b9605a43119315187a1d34905421d8c52372c0b486230c0a093c10e9315187a0b7c7d4835523810876127812b049e036c11a86291b9605a4311862b05be08743a787490e8648049758cfb06ea4d4a10ec6291b9605a410e874d0c41087600f862b0c4618a46e5816928ee093c1d580db046a42a40b5816d176e1e2425982bb1872391c1a893dd1e4200b412c9287297e1ac434a821d1101096600f80e7261a10c412c911aa153093c259862b0c4618a46e5816905be181415d93dd21521d1c8e0801f23e2422c2918aaf250d42a63148dcb02d218826e5d0b71b963d6e2db87369b974d5c6e54ddb8eb207348fd8f5a9b9738b488782c116661d644b38ddb095e372a6edd10f1b320b04010928d1c5a114c20792230b02160c009801509d622043ce90e31bb61c942618ea785c20a7a6e5c45d097133d690c8cf49b1b3a9c689461d822a1874791432f85720cba010c77300412ff61d08dcb073d2bc61f582f528fe0e7c5fe4a7b95e62b8c53d8af10ba62bba66cd063091641aa00cc66f003107a60488e8e8033007c17081e90afe16042dc801919b21c9428c8b9f1d1e354c96b825c99b3007c0f485b90afe160400c879f11c2091c68b879f05c248e20f4c79f03d2336485486d299b307a43cf82e10386007c3ac8d8d05324c942c4877b0f02490c0f081db19b21e047478a05252a4b5c28c524385c2070c160829f0036008c50690231d1e) (ReplayFast.packedGroup 6 0x102441987a70267109493e849921c20b4ca08408ba21e46ac8e5918d0382049c0b8900f008216a405c8e171c2a386427a83430e72281c44291c92276053434d84eb09d239743d6850301d2270450c8bd5237e08bc2b4808b0892222c0c7934b02661ed268fce1709ea13c48e891c90d1e347ca96441f883e3ca62aa874b0e8a136c12341719c2e012c09fc1e302e204f609f813d1c4d3ace093909c9cbb078479c90ca8f0f0d142d3867d09e6552c43988690fe6230472e88ba842f085c75943658f0e0d92750c2f71d410ade1eb82b6885301ac21442d986fe0b62792c3ff1e510f0e08094f0837306e41e14f2394ce3c8a313c6272301090e0e182429a13077417b8d088aa300542a84b1f87d6416a272c3eb09c9005e00b8b1e9b3f58549534cc19b3e330276ac5a9205d1e3600f878c9d6708248744ea9803e407a1c6c38d224d149638c85248fc74bec57443e791164a9444b83e70fc60b2c0bd93e29d4f08c495c4e93a39e4ea25edd0e705321c847534b1785e2090e7498b17059a0b441f6812b04863aa43a38dd084870aec58b82431d66181483083ed05a20b349748bdb235e44225edc59309663c945ed4eb3962e0fb416882cd1d2604ac3928ea91d660e7c1d093390a313ace58b82cd02563a3a754d1971d1d37ce0c5839e98af45247c081cb1fe52c5e15d82e6848717dc12182351d260874a508ea918ae541414d93b31be633c41128013003650dc97588ef22420c142868b169d533a4c10e94a11d523acc3a382d11912499c68b4ea99d523ace749821d046a17dc09394429d533a4c10e812b29420b441668c891d1e1c2c1cf4e93857618ca314ce930c522d0a739c5d31d5918a63148e729d272d0c1278ea9057608740958e929d5347bc875927524fd3a4e87f85d30e4a572431048d58f2623522f8c5f10cad187611993a10c391dbe5ac879316b904963b7852d0b2255bc2758125028d3a3622b8e7b894212e26e3cfd3173e371c7464e5f857e47e271dc04529dd371e13a90208d0b1a1425c4c318bea14b4618931f004613ac64b85830e9a19c4a5847a980b21ea4a444da98c92175a6becded0df212bc3bd952e9acf3f0c7094d3b9f9e2772685d2631a16018c03290ca80df092c17a8cc300d601bc8654d1f8d1e3ce268dc8db2bb252648084ce39abe236c1bb4c8da9f612ba637d17522d213bc8ab464f83c61d62218c64f08610bde09394d70cb2323405c95c505420afc9ab83e1013e238417b831d142a1fb445494e91c9e371c63794ff1c9132de72787391c91323664688e098df534c7244ae39fc20bc21e6cd1b15f21ccc69d83cd15c530e615c82cf05cd3066aac933a97b7070c8f1812d0bee2e9c14e4bd99842248a5d7d1e30f120e8258bce9326d5282e5058b16837706ec2754b91844a0f048fa824691ab190430788d4845308a473d4af193d20e4c59c4941aab2287473c430986121bba3b9c77b0ee61d6c7d148838d8e21ee3ce944c8db73d8c5a745d38ba61b6c5ad45d394822cbc1e38ae911062d747ff801f0d8e2d5c2e990ef21ce18ac3118a690c561b1cac9873702d1174e4418b5d0e462d5443d8b53148208b459785d316a121ee4418b5d10f62d0c520822d0e3e1e7459783c715d21b1c7ff801f289a18a49c68d7d16b205a499d92c31b06223c4f68b190fae2ef243dc88316ba1c8c5aa8a41165e0f1c574851316a249d45a9887b16311b6e36d8b570f32070c4cf888316ba3ffc3148a41045a0b8456480ef12822d3c2588b43010a509a4a0c0ef0f3208b4321894101720b049bf856e928303bc08a87c5112234f44f646db96b22d5c3cc86f71266290449b8883225644a44a08af113da43ac69e9453111e222c2d388cd10be2f6436e86db24da17ac5a88e0527b207fc0439387168612cc5a74af192821bdc8948b5916ae24cc49b88832256267c69a93db0c7618f42d3926d0d422d424a0c6f722522d5c37b89ed21d64e12441cc19148111e615c95d281a349ac3f887bb0fd620fc01d85eb013a11e49c0927701a11de63a7894122fe30242f88779296d1fee1aa878f86a2012c0f193ca8ef316cc66685f3230d186e1d194ac8a5313d467144c18a064bc2241c4571d35114e2d993971c7647b495e44158b6a10521c8c453274d019e033924885f3115cab942598dd6564a0f7c52d00bd046663783a50ff620a41ee40cfab2e008c64b4019843a372c16c8019019e04648b941a1848e3334a0081ee819f2e7c3108dcb05b22e7cafb8dcb04b2068400c821d05b22e7c2a4874503c60be4067848b22ca3b7413a8cd885f302e4675928f280208ec66640cf973e033a08ccaf11b39033e10e82d91dca0be48bb401985b2087408c91770032033c77282f984ea41aa067d1770efe41ac13490cc8033372c10e82d90232456c7c2803d22ee096415081c1019e006441e87bd05f24efc87d809d22ce41ac4b3827503da220c772401985b208746e5811922b656dc6d491770342096400f86b5080e3b94222844722c2136c28f801909823b54b069582819f456c01e95b70216033c3de883d0256359c203411985b2372c1508733038204648ac83911ef6120c294810b019e1ef42f18eb28a53372c10e825900324224241c2d902322d0c6e584632bed0e4616c8dcb023245642418b4308c657d208cc2d905421ccc08c83910906)) (q (ReplayFast.packedGroup 6 0x28821e3c02f21550bdea5d82c085db56e4160423b813e1d3c84640e58a063a3409490d12b261bea04fc8e104760bb40729223013d0bd604d87a885db51ec04f80e507d20fac2078583009d08ee0729535013d083e58d89ee81cb117404f40a1878e266a04fc09f2b8a395c470409fab8a2e7c17a824b1d1e027c3888e38813f0a841f082f5041e028404f823b00860bdc62c8c77189e31f464082c10682170c33f827d01ca533a107c2a107c20fa41f680b9099e52b41768b9f041e392467f8e55185637342269318841f0f8405c82ed007a083c238902d05ea0d04727826f186511c61f080b905da285481887ed1afe22a42388e17089a3052238c2f50ff232dc1378c04841f33dc6728cd51a0a2fbc22685eb08e104a622b851708ae12e425484a71d1a5514281850b0a1210cc4e9910b0a3e3494386820f044a432c6ea8ccd003e130c3a2908f0a963e7439585b3225a1e041e681291a1e3cf45424781abe648ca094c29d11c604a4747420f9a4a147c88583ed07d6083c1f487810df61d3c00c8903207e5274301948b1ad623bc0f249d3a21a21b24e0c5b3127633324d8c5031c0124b64d88085010e25f2455c4f50b5a22aa155c48f055523f6aaf92e891d3128494d48859d1a36e23fbc5a90fed20d624792689017010427a8784816338e405842ab856a17ac04e92c127a63092143c2ab074a028c14347af89ea1eba3e7c0390066010473243d993ca0f623d7c5ad026a19fc41a47858f5e27320e3c5f5038d1d5e296931f019d1aee7048f4714e117169278ce88b771aec9a088e88b5f0d9c94a44fd966630da235c92b1b3910ae13e8bfa86630cc45f944279cb6437c752441daa6a482a198d5d31d1d0b2e06a81d712263d1a13fc6410595099e3cb91ea83270e54496418f8b36039c64f875682c3228c92c413fa9d6487c00980151da104be2d5887310d21fcc46089c10491046e045845d0ebe103c7d694eb1f61022e045848f031e00bc08d82b11f21046e045848b091e00bc7cd818f02364d5c79a411b88ba1cdca20953524461d7c25c857f0b0639bc7db8011002a3eb424c92f1117613f428187eb1f3e48643d380590856171412f8f60805f049c08d802f031e16ac045848b221e012c803813f02c209243f688a90fde228c3f5880b0f4e04bc8dd80451dfe00442f59183195a53fc8d88659098612fc22284570932468c90c805917c6109421390d909fa16ec2748263226a0d5c198412f825e022c245818f221e046c0259007008a3bfc2f5827104ce456486c9183069211e489a944b220d04be093910f031e022c245812f02c30ac48c1412f8116122c0c7910f023600bc0259007027e011477f85ab047217ac12487eb0fe21f3c20e9135026a064c0b081c1025e441c051827f2305064e34f819322b21c442358af7270a2c1220ec11b005e063c2d5808b0916443c00a804b200e04fc12487eb245a011477f8691143a0e8c96a9107083a45640c982b913a51076887808b0916046c0c78015008a3bfc20e85ae825f0ae4071411b8116122c88783e1110a063c097831d0236401c09fc33f230504be045848b031e443c09f83e1110a04bc47e81db03c21e1493048fd8242059e6619260827f0a9c7599106825f04bc0c785ab0116122c8878eff006a09243f688a90fd620fc442812701be025447e412f831e16ac045848b221e3bfc01a82490fe21f3c3f5922d027e46ec1f08885047217ac0e081e3200e007c8c18167024e427488380a3050a09fc14382c3226a0e8c348846b02c204bc09b8a1d23620d242748e5d1ac6141c39f941088d71e9c1f9819302a645643888d250a32111422b84fd234601643d2846b0849059e0e0816702c604dc09a8193236244d48ac83490d6e2b0a09fc08b0916443c442818f027e401c1a28a191dfe2f7c0e09183056249ec39c8cf58fde20a41ef4bdf8502049c045848b221e04fc803818f0542221445d87eb01be02543f688a9107e16ac47ec5eb0aaa153439985210c2a11ec32c88fc94330f840908a06827f022c245910f07c204fc442413d827a383a4e0c61320512636093806e910b022c247848b2366443c7d8418f8116122c0c790848d6f1524a31418f8116123c8878f4e8117022c7d28605214a4d5c807808b1f4a18148529097056605c48e494411e22117439b95350972488c28b857f23a2126400884fd0a0622ec8df92190fd601643d3842b0b8a097c870417188ba1d7a099c66f0985022e88791ab239605c48078e17024e022c0718e271986281c788813323a215543a58745231a425c19f818f088a12e46d484c2831f0a849fa84f12392099c34792f121c2140c3ad8cf504bd04ce88791ab2396049c04580e3054205c4807918d212e568c3f788a3067e13d439c868d0d6e11145ef408ba21e46ac8e5918d03c207040938171201e01042d48e17011647445038f11031e10042788d1f23921a3c44290970562568c3f587f10f4e1f3c099851925e21c44097916503260582099d1cb1c2e281c788821b09fa140c8df80590265063e70b91cb140e3c448c681c1131a063c86585070a1647248df8137089227024c6c5170a3211143889165066a064c4c64a0788c6342a0c7d18d038201040c78a0722ca09c484b4a07a39204dc692844513834d2c442c33f212d063e27e821b2396140c8df80590892) (q (ReplayFast.packedGroup 6 0x2c3e2af855909662d8a57fc4f5195d29e6223881493a719d481545099a0e2e7c284492ba49a5472284c5091869249e2af8559038612c41278aac911300f443ac5a917e901662af855d00b21124212476f891611ca284c2751ca113861a98355072a048a25bc4b3049d0dce58a8bec8663020c41393a5032d0c262ac8b56812b0e046589112811f04ac11a81c3024e023c04a82d905be29e4619825d035e06cc2c483091a2249fc5fc848712550c26047809505be29e412e857f04b6004411a8c33024e0b640e184b3255249fc5fc921f125502561bf8e8f011e08d40e1837f0702236404a811d066235b44a1830886631734a7c4309811e025446c838103860dfc05bc63321721b1ca5f4095811e0dfc09383312a35023e04791130dd602dc16f82d914f2049c11a837f023a303c04a8235038612dc73c821303622f1c4708cf727760b0204ac12714f202dc16c82df011e47bc08e8235038615fc2c48bf905825414768935b044a24ac1b694fc811f29e405b82df05b2070c0478bf9046a12dc700837f1d6a0764310408f824e02dc160837f05be0c2400f8bb705b229e41b9808f036246dc27085810dd61b32047c37f046a049c53c80b705b20b7c00f8bb705820dcc34f9435063a354c150810b0382309425b8cf125a615fc9ad8151012a02d4843892b011e1ab4284408f84e209cc0478e6e8a13070c3b78b5116ae387443a9031176a585a270c2df042606c490b837919f6274c0f643739d6a0d441b681cd0c4102de53c8127003e08d40e1837f05ce3fac08e82d504a6095427084b308ba14248918c45180e089441180b706e6249c5f99417225a22245ef8350924f32241a8450983860dfc88995950dd62fcc3198c892b25138600f8a7905ce095412984e1088208d4093811d03863facab98f21124e35142848051224607347a895948a130dfc2708a7905ce095412984410a12049c0e18feb26ae551457f95931d6a444a57fc37f0a12070c3198bf3282e039431044e1823a0dfc11a851722222c5427081b30bf529e61bf8e8e94ef29e453b8aff0c262c3a40dc1c310353c0e1d284d29d0b417c248906a8d1716cc3458749034139ae7868f1b1e323a1473582ab1ddd295e3378a569da715042528dae9da30ae4a8281e4940701140ed8a02814326040508994942f285caa18a5e9d8f091c3918c989cff30946274b5f9cfe3b1c5af89f103862dbc5b682310c7e404c5a84ec793e22db411881c316de2d4430892c3112222e425992fd168939fe73f8acc9d67183c6c04e7f85be2a2252bca71069d0eb60d283ac83ab295c13a81d487b31a241ec47578f26537204fc09f0ead0b2e04f82ca940f027c50345af813e16ba734c09f1e51107e04f841e8d77027c35d418f813e063a4e0c09f1381049604f81248247027c0914b91813e2e42618c09f1861359e04f8d669bab027c6ea4da9813e36a2732c09f2005397604f936a9a17027c6854437813e10da5d3c09f174d068604f81a09cab027c86b4a9d813e2a723bcc09f0ef1033e04f80ce89fb027c27e4e4f813e46e2724c09f1cd12cc604f8b309417027c5054bed813e2fb271cc09f2279385e04f90e49c2b027c86e4219813e08621d9c09f0765384e04f8f388e63027c3984e09813e433a189c09f062512de04f84b69c03027c846466d813e19b2244c09f091102be04f80ae815b027c0564bbb813e2eea6f2c09f1da5279e04f89e69a47027c6914dcd813e37926cfc09f2c3d35fe04f9412839b027c0e646b1813e1ac26bac09f1b3d088604f82209ad7027c92e4d63813e469a68fc09f2195087e04f821e9a0b027caf14cff813e4a9a67bc09f2b75295604f8a5499cb027cacb4cd7813e5642317c09f0c5d335604f958099a7027cacf4ccd813e3caa65bc09f2a2917e604f85f89967027c8904c9f813e54e264cc09f2b31325e04f95869913027cace4c81813e384a63ec09f273d31de04f931c98b3027c9234c4f813e495a621c09f23d930de04f91969867027c94a4c2f813e40f2615c09f225d309604f8d74982b027c8aa4c07813e41fa602c09f1d8d2fbe04f8f468d17027c3454057813e015a482c09f12092fa604f8cd697c7027c6694bdf813e3332599c09f19652c6e04f8c9e9627027c64c4b05813e325a57dc09f19112abe04f8c4294e3027c61747b1813e1ec2506c09f1419286604f8c068d27027c3494a03813e2fa22b2c09f0ac9175e04f85d6828f027c0a34935813e24d2473c09f11cd279604f92348eef027c3bb4469813e11a2493c09f124d108604f8420848f027c1234225813e08924f0c12b26a9272e04f90008bf7027c2fd4991813e075c96981dd00ad2616afe8b6883a308b4a1192a103a12536978809f155e1a4a470c09f174e0a7a413c22f27610c5604f8315238a1c9400e8247128e3e2a3dcc25505cd1ea62e6894c8213027c928810920050cae194832b1b8d11863bd84608c6b02044f645f78bee090c12786348f03070c127413d813e04f21dfd023255d0b3e04f8215059e0efa2efc7b90bbe4692313c6270c59170e36186cb0b35055e0e081571406272c4f0415782ae056457d44f7804a2c6221ec4a10879114e04f816908a5133ea568f0288e30cfc01f882687db13dc5cf8e7e87d7227c589416f82de1faa1f4c4a309710c7e199831f066a3efa1f0c9851322) (ReplayFast.packedGroup 6 0x101c28487af0b4e157c01e849111ae13d42de85d7143e22142608ca7158a0ad41f64a1f892237e42ac8b8f138f111c71745d78abe3a342818e0d158a0ad46de45bd8aba15645d940618abe157403044c18a1213d43d78491038e0ee420384b90a2e140c4428001098212bc71685591785130628f81f7040208142ac811d09561a4c3ce8b9d143e0cc44e3440780ba14243d785a71bc600f424888d71c52101c5cf8c22880f1244260803d04ca101c7088833161e1e9c02c8dfc877314243d7873907723702260c44d1c790ee63d78733038e12e42a583b9094614cc2ac85d709862d5c3068c6887731ccc2aa886d0a96071c25c805d0f5e15742ac83b908962ecc6be82e30a0e36a46ea84c28897123c2488dd887732e7c0e385bd038e12e425487330aaa14243d7873900ba02e428b850b039a3bec7458db1077211345a1405d8f5e071c2848ab30e661abc5888737244651043af8583002a017460387eb24d633b4260844a980f51042af855d0f4e20fc1018c171c1a3864a4482e31be22ac202ec465027e2ab4717827500b92c462af8cf324d61fac3d3883f0406301c7084ab3838e14243d785a70abe4d5c5888ab319e632bc1598871158a1fac70887a7180f19a4a208dfd1c7a231c6114ab3898a169c9ab855f0e6e04fc91194410b060054978850308960acc6038ab2889715645568cf919c22fc4247844b171d301e2d3855f056621c456287eb1c3237d4ab48c169623071c3d785090b4e4d5c2af855d162213cc67682b310e2488ca208e2f158a1fac02e8e0d0f4e19a45fad4891bf12c463af8caa95672b1465347af80021ebc6f780011a025104725827518591ebe0e380010f5e381c55985bd1c692c3e28184a117952ace00087af1c0e14242d684ef17ea3a3470f47af8002392c01e85090b5a071c000855b0ab2111c13293491c3e38d4720852d1735071e00087af08ba37bc0e38e4a8f5f11743d74ab19bea04fc6fe47af888a1ebc6f4803d08ae21d470188330f4e01642318c288f5f071c3d7846318152ab66738cf3027e33b2273cbed10e9071e22b81c7088a14242d68265007a00045568e1f1c0e2fcc27a8cbb1c82050c29684e72ade152c2a685071bb52ab62d68265007a124443a88330f4e20546fa8dfd110b156c2ac852d177107d62ac8baa838f1114284803d2692000471a887510661e9c0e384571bf1071e22288151c5d00062848e5f038e1114558888503ea000401e93491c5e33b4231827518390006222855f0aba31b427793492a1a000401b886b17ce210422c842518c907d672f8b0f038e07d433a90b91802157c2ad855909662f34096811d18e617ee29885fa83eb2c3c0e38e5f0abe156c2ac81f51802090c2598bcd155a14b47a849cd8abe15640e1892709622e9406289bc83eb19d42848ab1110a16b40e3844504ca00f47088db91566273441e87f303ea339a559cb0f0a12071c55888850c6642e427a8ca7260e4bd428985050f5a0b5c6598092956311740e34885838e214e23187cd9bd2302c3d7c27519b5071e33a81c68d271a4c4f393070a0a14bc12341c7a71a071c5878e5f18c21ebc64e8de30ab6156442984c31b622ad412182a91a8516666f4844b1815071e3e681c70a1216b44428bf504ca13bc5588aff1c522acc6fe94870a06162c2cc844117c24312559c4471c792ac628485ad0f9a22145fa84ef04ca12343d7855d0ab22ac46558bb30a0632d42238ca095631f34442848d161e156c2ac8bb90cea214e429863309864cc404984db1965221672f8509161e221425c84ef18da071c2ae855918f22e7c5f3844d1732140c54cd21905cd22162ac8b9518f211347b9812b17cd214e338874d0c651f363d7938d038e397c2848c6b1bb2329c3e68df5007a3864407844d182e01a4918480f8aba15649a4951717311f360e38b0f1cbe31ac9c68dd90ab236e470c8447171e2a6406282a91366090c6a647afa71a071c5878e5f0a122c443d780390f9a376427a8bf31bea221440782af19cd203e2ac8ab08f9b142472f8b0f038e4e3458885a10f5e2acc04e855f0ab636c43e6847b10ae1fcc40747cd8a124e3472f8b0f038e2c442d087af156617bc3e68d42901f07d466d47af9622318463587af10a6547462687cd84863dca3d7c6750ab621bcaa58c6d101e1f3445184f500822fcc63290b918b60d0c3d78c51029a1302588cc79180e2c4470c4c0789ea37a2588cde90b5a2fd2559c4f517e9071e2fa8b0f1cbe15742ac86750c66071c63c8cf91c7a3dccad387470e9a0fa46e480f7025a089412382af0a1a2aca0e3cb0f0a12397c0e385b5162219d42c18c0719b609d4605812b098530c6a8688730fe607d46d84c078ab2301c61884ef18da33b46fc84471b7a0abc54c4c319862319461a8c40986300f45f98df926921134608812b1ee5301e6188c0718e530d60218bf2980f30c401e8c0717e637f2603cc310cea17d457f93070a72130c07b812d0bf5017602e8c1c97eb1234a84884d19211716223844d1bfa171461143739902359c29987270a5e173c1b9443d88ae140c21e4bf3888e27345f6d26f10292c3e587892b849e3dca44acd431bb236c44958894961f2fb4587938c97db070c0b48bec976f2edc5f94bed97da33440958bf397e209dc67c4bed82562edc6d2827517fd2ede13982711851)))) (q (q (ReplayFast.packedGroup 6 0x499c2fc84a3090911d600085b308e91326222834b146e13242d990511a4d16b62228001090216b40b184910cd51e1e2af855b0ab22f32335c00119f6480c33586898d22050490192f50dea12e42518b130e1a147a335c55f0ab6519c5d88ba30baf128458a45ada4062324094844511d5169e004950a89cf058c240803d088e139a066ce07019a37d2294c0c31389080e2f9874f17be4ed2066c55f040620fc45388570f7a1db40fb82050ec616ac15980cd27be49a2240c3ab10a61202276c74f19f912061d58de90a3e00043888d9304e6336a1d5c45d2a6a000219dc5b3124e326a0c2c0010b6617d44e68e010c6212dc1278481090a0eac912412f902a04bc61441638002061461d816310aa31820b1cc79000231cc0948c6502c62f9c02c884510de061461d833b18da13b428c8b1524063144284c689027605da276c0010e2209dc62a44c18002156c2ac8b9b0a3e14cc5ef416389da130463f8c73091631ac2ac846302c610045a344ed89da2e7c5f344ed98f2130463f86b504de20cc62387a7107e01643b78c6505f231aa260c001098219d470044c180021d3c639444b800216cc33a94b0887b00042d9855f0aba156411d874f0cd619c44b8854b17920dcc5e7418598e600040c28f5b18c106160c284f118da31e419dc0010d1e04a46328447102a210c42882e318fe1dbc63595670a5a351c011854b0a0a1d2c67242e38d1e1d3c70094b705c619ac5ef4185830a318402e8c6518f208fe22381c797da08fa0b1c0010ab6156425c8bd10a66147c2518bde80bb04a4000c05d0002058c0c2d441188231e413a8be682c7443c000412f8abe1574a814001825e378c0b184c1025e000428484ef1c8238a467981850fd61e9c41f80590ede10f46fe4185a4f637020b1c12f09da130401b81c70676058c679804b0002142472081851c223db41508dc124f60d043f593f510d211242944163825e13b426080370a1232bc0b1844b10d214a66fe950d000239047148185087b10f47084163825e13b42608037038e14242d6833b0f961fac419840919e60d1445d80870542543c0b144ed825e378a260c12f1bc60cec0978509098213b42778aff184638a4987953100cb01940318d0889db130419d801f025e00042848e41184613b46578cf30086061470880ab1f4e075c0ee87591b8224d439c834102d62c22276c001025e39042848041030a38440558ce91bfa2fcc71e44c1825e071a19dc12f0675112e224805924de14a219dc127038f0174639412f8002071c6f78509067636c439c812f08960ac466d412f8a1200040e38def025e0cec6d88739038207d464e82b919b600fc2768895024a3772225c55b0ab22ad42a48ab88677071c09781f5193a14242ad8cdb06761fac41f88692a9637740928dd92a3a350c1dcc2b905010cee097850911760a8414041c7825e071c0fac1e30279071e09783b90896130474681c717d6112465041c783ea0004284855b09ea071c19d8449185a307446b878717e10cee74680010a12156c703833b2a9621a44608cad1b691306097844b03ea0ee4284855b0982169c60b8ca7089213d46fa85d71c1a235c3c38ce68baf15742ac8503179d169e0fa855d0ab2122c3b7818511ae2ecc42784f510822fac65580592a55130622583b9000211d6616844d1c95112e1dc844503dd0ee61dc84078242281a1dcc0010a1215742ac81f526920ee419d84571d1a2e3c5cc880f0a06122c71a43b98a1207d49a483b9080e0494655440789ea14a40e3844b10650ee628481f50b5a000420384f50771112e3d380591839101e5f58cbb194e0164245847487730004284855917e62eac0178e4a867700042848ca11bf2381c27a81c7030a37d20fac03700822faa0f7c1211a1504be02e812f18c1071e2ad85590a5a2f420c2c76f109a3642097c05d000231fc620812f18da071c63585eb09161dbc41f88a7030904be021805d000231fc28484ef11ae5434097834118b5071e02e8c5b0ab6156429681ef0ffa31341138c51074a2d020c2c05d000231fc284951318b5017602e81850f5e12440fa418587720cec0c287af038e142420393e1195e14243d781850676071c1dc8407098a2ab41a28b10880f13142af93e1027e2ab4653840f280a488c4388e190b06305c00a87eb25e21e9c463850315610ee619d818500ba1ebc0e3850907723834a8688730fe64f84653887119cd0ee619d818500ba1ebc0e385090cd20ee42ae94050ebe38bc5fa8c1c8773212442287f310de5434556887127c232aa19dc1851bb201743d7850919b60cec6f183b91bba14b420394631ad1101e2848cdb0f5e01740c28dd906760ee46ee8de303de350c4068db0877300eca86812f068236c219dc33b1862377219dc8851bc5061602e87af091e07d202ec5090f5e169c0e380010abe01741dc84070982287c6ee84f3193a06142eb84b90ab615642518bc31772314c20f41858f5e14242d381c70972287c000855908963a3425284a32ad6145c28f84db083e14440ef8185003e2acc05a89671bca24d4aba8b9d161a30dc19d4ab39b620ad458a80b90ab2350c55982c115712ace2ad85590f3a15249ee8a711e062d0250fc55b0ab2287c225852d0ffa07bc2a5854d09a650dc6a18b41074a36c250fc55f110a175e6ec8ac50566336a260c1c70772) (q (ReplayFast.packedGroup 6 0x36e20c2c047001200040c284a31cd106160b184810922123400480011c3e1d3c2aa40cd801212042af855914b6297406689870966080a066c163090215640048a5b0922157c52e855d14c6011c01583ff0002042c06684c302f21114276842d0a5a32ec703953b038e392a066c481001215642af8a5d0962080a023c0090902058c2ac80cd038604ec258804714b6294c0c285c51c7904ee2af855914ba2e9406189bc819b04ec15081fd0ab2002406641fd8002061454f8474827700242408559027607f4259804714b6080e529840114bd07f6004802b0abe156452e8a112a520564657413b827600240b18559098607dc1278e4083ef264c551413b8012058c24085590922033652d80479b8200ac0b181cb195d002601581ed008e0004004874f03e60004004874f0a96000400485b3008e00ac240813b019a19c45f18649003e080c1b940cd8e9e4d3c2614009808e00042ac8009087a07dc5d58b8f03fa04a40158163090232842788df90a5a033467041fd808e002421e8481027615640fb8bab171e07f42738449090204ec0158cb5185213c40958e2f0266130c2978505040319dc12341fd805612041ff8001197654ec27189b1039e381a0fbc02b09020ffc0b18559091a124470f8cbb094214b4703953b172a073e2238e4a8013011c015848107fe058c000855b0aba156425984b100122f5c5dc849102f232ec251854b0e8a1d2c5e882470a0a54ea004c047096212cc22281c10902058c000869f0eda1da42ae85590a9200240bc8bb3177e2f0c21681cf1c3e538c2d18264839f058c240803d0abe15742d488750c1e09944198bb50b4e37d2004c549008e12c422281c10056058c240803d0abe15742ac84a10a5a073c2d4849110ea2adc41982a10f4e2ed40048425194210146fc41cf805612041ff80010d3e1db43b487630ab232ec703953b038e2f4c3308bd4808f00ac24083ff02c6157c2ad8559179a011c5d284b90922073c2968549179207dca9d8cba83ef058c2eb8000839f12e42af8559174a156c5e681b30056058c23a81e7139a12fa023c5590abe12040b18001174a12e42468491030a387c4e6823a805712040b180010abe15640158047091a12440c28e1f04a216cc3a78d730aaa44fc6dc81cf09722cfc2fb83a51a99073e0158047030a00040b18481091a124470f874f10da155422581cf027607ce25984b119f9073e00f85b305c63e742198d7c808f0004206844b0056157c2ac8ba512da011c0e7936f0f5a07cc347864d0d96024a0f9c2150abe15645d280010d1e521c25741cf8ab2112c015804726fa2cf40a880010d3e1da40fe81f70ec62f0c0e78001081a1a3c023855912da157c5d292f5089600ac0a881f7040208149c4877d141207cc25783c30b26041496989b90da20cc42898b8e83e70004206868f290d011e2ac896d0abe2e94000840d0d1e4bd4225802b0a5e07cc2aa8483039a011c28785b3198224ec2574483820a040425592d30d11011e000840d0d1e4bd42af8559174a25b422581f30aaa2f0c0158151039a143c0c59219095e480c5958adb0c9a1924a9f8047177e2cf436488d511de3d0c55141f3881a112c297855912da157c5d280010d1e4bd401581510e9e1d2c3d681f3048e1ba437a8047165507ce32681f301251036225802b02a200042af85590b7a2e9420684830e8a151c10a81291bda12ba241c1510056112c2ac840d0abe2e942de80010aaa04a46be440da72a156459e80010d3e1da40fe81f70ec61034b178bc3039f073c52d444b887a156c2ac855f179a00ac25984b102f22ee221ec55b0ab22f4424082f5973610045dc41858902058c2468e1082f312040b18001091a124470f84ed1c2105ce2418b14808f15645e080010d3e07dc3b18179141100ae02384c9000217d417a85b3008e00ac34792f528fa14dc29c801f1902128c49d900d1c464a64009821d02e500ae00085f505ea011c0158185096212dc54f42f58b661d24338862c830b120400080470056128c09d85f50b66112c3a1801f190104ee2ae85590b5a2e62015c5f50b661a9401540478276128c2a881510902058c17a8047030a17d421e840109810bd6000869f0ab607dc3b1855917722824595853302f22f7c5e04047800204ec25088c9008e12040b184911c0e38d46c2850910d6210402c8061185a3434698413b800223240238163090200f41f7855f0aba156430c805d097225bc5d28491030a118c7038e351b0a35647258c2d02760bd22ebc5f5139a55020e7c3cf039d154600088c90aa22f2c7468b148aa30004464848109422c542a885ad8aba15645d98401179d154600088c909422c542ae85591732000446484a1162a129425180470902058c2ad855d0ab212c42598973176655ac5eb89c309da12441e180c31c0e38d46c28a630a1215240ef886b0aa224d4420812e808f058c000855b0aba1564901834b19f6011c2d688c9245e004caba85d70cd6128c25084b3162a2ecc5eb89c30186298c2a4868997be1b42335c535090a186439645d789720004464855d0ab2128458a8b988b5b00049018cfb008e156c2ae85ad0cd6519c3c385d7172d19ae34480008b5b058c0c284c9861211d6240816309223902023c5ad000212041ff8cfb06961a449018f5d0022004c02384c90dd611d436a87250f3a) (ReplayFast.packedGroup 6 0x146417382cd1d1e360c980831680c70684348824504a21e7c49d8063059e1d14609808927ba0064173829305c7320428c408983421a44128879f00c60b3c122893b0e8a091c60982e301120c6c3cf8745048e1bd40d085188113005400e80891d1d0b8e1b785cd04c2007453842cfa79e33ec0f6406384a21e7c0d0806327ae273c9e78cfb23523c54167949d29664ccc1a480230032122457186d729210b3e03182510f3e4f3c67d91a90d2209149eb818f03421b4c1a482bd86f600643dc40638d220914128893b0f3e06843a281e118261b4c12382bd06e20c1c1b78d1f14323a3c031804500590af60f081db0f3e39fc7478045140642747ec8b9105c2035c2588b1c84a3068434882510da50996077861c84a30d2400c82f0847f1d243a185b30356091c5f4823e849f129c21d41ab843a19d41788e5f0e9e07b410e82430cea1e0c00f874303422a7c42a85190dea1a2c1a68f5117b22a120b1d1e302c60b9a0d0c6c503561d0c00f81a10c3e29a45f441a18356007c3a186c50d8e1e740d081ab0d8a08fe10e8e22843f0b0c48d8946840f004c5d0420585a23df20d5c6bf0d8a1b1c3ce801f03561c949ee87110e0e068400c9611128e3f442ab82eb11de08d427e41ab8e221e7436386c50d7e08140d581ed0e8a006400f8bad034106ae10f8207040a1e7494b801f0d8a1b1c47782971e7a06ac36388ef0f3a21546728f99150906ae10286c5003e087c10386c711de0a5c79e87110f3a4a5c35f874526b63394123895f128e2a146c681aa843f081c67d879d252e007c36286c70ef61e0c3748a6927ae1bac0ec81df24a22abc10d82cf2ade180a103c711003108163888019024e03341784203872e09548f1400180020f9a0fec0010e69073e00083e4838f0004103418580021ed20bcc001113905de612826082eb12a411241639c120e7a0a0d0d1192d04be3cd8dbf1bbd048602c872681bf580450640cd8e2201c60388745173e188203bc609150501c6362801f0d7e24ec5ef406784ba3a3a032c7431381018613a8e7c80bb16bc6128b3280b30b9c3298396801333bc57640038ef6070c17f80e30afe302460a889f057a363c16e804b1e29000600180011c06002413a8ce080030004004807702ee016413a800880b30174679400180c20002004c003000201640048c1100c3115c69240098012048425e40598006002402c8bff00a6365a02ccbb700ce000c02c827319c101660048053824238ea023c071003a012c0eb81dd043d00be92592af00ca507a015c04b02864e4c2b080e08007014c22280090006274c1d580cc8007011c1d5802b1bb2016442488430fe62144001402b8012014c06f8047088a111c0178e1908e6213c42080610055037e06f8447089230a206fc3ab0b3103360e78dee808f011c1d580cd001204946f140cd808e119402984470199011e02983ab008e271c6ee4053808e014c00480df183a118c0f78e2881bf011c0298ced04ea38ba029c3ab00a6037c3e640038012157c2ad85eb08f6378c00181f51b62327466d833f02ea058a06fc05307560024022812108c6493c06f801f0ab615742ac8b9909722e6c28384e31bc61cfc68f4053973e014c18e8141001204bc42487f319f2372450a82b11cbe392a029c14100a6000434786d30e2205de5db8da482832e7c0a08a7910862144000800904ea33cc09282e319ce1dbc680414194f2210c42880010012308c09282e3182e1dbc61640cd8012050470c40538012157c2ae859d019a05dc097842508c6014c92441778ab21e9c4198c49119e2fc42318b8e819b05dc53c9229019905de00085b30012392c0178141824a38f2066c0010b6629e442487f3028234040bb80cd1c3d05de004951d1c8235640fa80a91b9e32ecad182a104ea497c616414194f221243f98009091603347088ce703ea36e4653813b8562568a066c0010b0200246758125251e33cc29b8bdf019a09d461140cd88c6147a023c0090002322c023405980c23464004855f1bd2231c3bf8c0a808f011c00480cd00b204dc6f18db10282101c09d8c0b1092211401987f310de05dc2ba8cdb02c7058c12441758b4a37a20b1c0011b62007c15082b10ef237ba0a0c33f19b504ee004855d080e04ec60540cd808e0024066850910d621040308d19028211bc60541418aba04eea448de8819b05446b481410012000402c804b02ea0d2c42a8d6880b300240008c8b1939011e02384f1019a1424435884100b10336066813b02c609d464341638012000402581f51eba35ea09dc009196a07d471e40cd973e00245f581f51845011e02388330f4e21a4a838058808f156c2ae804709b2135c00285750812111c2248067973e30a2023c86b1082011c02cca7900c201640048cb508de34aa02cc0591852111c097404790d6210402c823f185208fc435884100c20024231802b80ce34aa004c0470056156c2ac848100120bd2023c55b0ab200ac5e840098ab61564004802b14ca157c5e68163096614a45dc402b86120334004848102c61564061802b038604ec25889b3080226fa015c163019a030c2408491008e00ac1ff80010ab2061426184ed02f232ec296953b137d06160b180cd0192120424880470056061425c81c703fa32ec0e58dce83fb0cec0004185896606120e3c163090212340158ca70396))) (q (ReplayFast.packedGroup 6 0x374412f89ff06c216241dd405980de19d402c80090b72005c33792e7009a1c2c5cf805d05720b8415080470f42070c00f92850cda307c038804b2be207740eb93cd1da63992038c65910b22b9c6938d491d0241ec35689310bda3ae2037c67500b216e4337804d186e01ac02e87a1003e152c39583730a2d01ae02e8059009a002415c866f0cea0b841508047002e1e840e1801f0cb21ccc87187590e46008468581f5274e35ac25c90870b7212bc78b810504b60d8442c8ae71a4e352474086ad2a3224c202ec059009a0024337867505c2005c3d081c3003e12c403590e30eb21c8c2a6845d03c2076c2dc805d1e2d01ae2588059009a002433782e1008e070c0358cc31c4e0efcaf880a50a261e840e18cff046e11745058859213501ae258804d0cde01ac2fe8c3680d7117402c8513009a002415c866f0cea011c00b87a1003e16e49228b9f072e01ac00e925119fe426c42c836101bd01ae00480d701ba070c00f8047009a01641cb8913173e144c25882e1017232146228d63166607749f5806b036a21641728d3b132a48443ca8af880d7002417080d701ba007c023804d072e244c5cf836100d50166388804c80a74aa42a1404d80120b8402387a1038612f47478053019a55640374009808e013400b910f00e2144c33781c31eca19d469f870b0e220bfc3d0801f186e33fc02c812108d211842a58a0d001101c60238675009a070c00b910f1a7e12e409992e715321c2c3d0801f00b20c3a026d10f038656948588e8f161619d43d080710e0e03340e195a51d1e42c403d8047009a4a146b5908f078501361e69434808f03fc0e18047003e0134a0480710e0e005c07182e7014e574c36487a105fe42c425c92e724324b4c1878ce504aa3d5a07fc1c3008e569400f804d281201c45ef80e305ce005c05382d305fe42c428980ff04aa063468f862081ff1b24066801f0e4e152c31040a7803e502474780ff24bd01c60e190b10f420504ad28e8e808f013417081c3028a3a3c023806f80de097a023c0710cde0b843d0804d028a3a3c0298675008e2f7c2fe85130d8245440ba801b0046029c06b922504b64bc48858541069e0c14965417585c201340a28e8f0cea45440e181750aaa18820bac0dd0f52096c037c06f0c4105160e184bc80e301340e184b1008e07a2026c071027a013461f8b9f027a078c6e840718e2219d4038910f225901c602683530cde1e8463b82e1072a005c0e1801f00e2330c713825b06361c2cb004071a3d20e5402682b906a6368433782e1002e1e840e1801f017201c49ee909f06163dac642806f19de2dcc5668b6d13461e541324071803e1e8400b804d05c20e54337835314e2007412d814501ae0ae46d080dd1e5a2e7c28b806b896210dc6e8404d83860bfc1ca90b1009a144c0c68ea10cea117438885b90e161e8400b801f0cde33fc035960100d101ae1738ea101c6574c1698d1f19de241c544404d8f4219d40e180e321622e7c00b801f097204cc97382e701c24b4c90c804d00d61c443858c3719ca4aecaba85372c2633bc544406b8e221c2c61b8ce52aea14dc51240478cee0b8402380538e2a43443759406808f4e9c06682e1002e19dc33781c309724b9c0238053069e30fc9c94053838619bc33b801705c2033425c8047069601ac375805280d70ae433b867504ba096c4f98589003a0bb452b4053838619bc33b801705c2033425c804706961b24973801f10c20c1c02984af042a08340358a9d190a50d437685550ba628b488a88c280a7091c18795750f52011431040479832558c214825d04be12bc3758e79003a01bc661928f16261a5a017ca7521a5005e22b81c30f42014c017804700e207740eb80171d1e236c74d850b02e9005e0e180171eca0bfc75083951d99005e025801f01ae57cc4c88017072d01c609e8052808f007c3738331008e330a034ca7106a5014e33a81c3072201a417f805308ae00745d495f31d1e34fc388801f0f420624198824714e61c9c2a58dd080d30eac034845717521e84198839100e219d469f82470676145c3d0801f0d0a0e5c3948a0d108d0cee3888675003e173c65f8ffd1a7e039c393854b0013216400440718cea1e8419d805307223a3c38a80712be604a4ab1883107870f0c8f7860915090f0ea3288f52b290eae22b80530f4201a419883ab0e2a04a431043ab8cea1e84034845717520cc41c880b9072a1c4436b912d25ee0d4c1d581898d0a145a034c07300d2115c0c484570a2d0eae00f893b10b90dc63378246867717e447443318ef61ba472443179ce2396c1588e62861f091c3938ce48613490438142f599b2417a01ac03528a10b3e6ba8cff160a15142828ece852f1b1435f894724cd0a4e3cc80810726450a122c79d03424cc20c4c189097105261a483a10692091434886c50e12052414981c302d215e2122c3490d221b143848149072e0d8416f81a101261e741498b9f048a335415c859b00a20a5c50e872512b2241488d429780460c3c14f41498f3a09140a4836105ce087c07d8b0305ba1c9489b829682930c5c0a4802309110a4e38890be84a32764061897681131d6c12f406383421a4403185810d9616dc04492a30632314c011825100320a7424382ff1e7a37847b8425180c61b2c0d083a0811306c49ee80630d9606843488bfd0032) (q (ReplayFast.packedGroup 6 0x447419c8323209505161588f9681ef16542c3863081bf1d0c0c740d9986e146206ac20b0436480472e40c18182007c3a7814501b2140406a40d98e8e1d3406380c10e9e051464f8789271a070c0828243003e23649979105209a1b9ca8d82e701f6346c16e856304c23ef415240d581aa2bec06381c3066e554206ac0c703860304082874f0c7236543c48a010126378485e8fa915ee2bd451787970192125c14640c78182090c3a3874f08ae12ccae480c701aa09640a281c3217252fa06ac1c301820414830851901aa1bd464f92d681ab2024185863f041d031e22b801f018e413428c40c784861d1cae4862b0c46030400f85131b9a4b5c96e40c592d60fb2060c0050c4618ac00f904d0182006428c8dcd0775030649580058e9a1d3c9058005003e0fec0608519018a036406a81aa818b19d485c83fb000a030428c824327ba15243a687470e9e0312060c39107f502de7bc8f6705463d02002c0b701ee001420a95da800b1d3c05b80f71f0e3e0c2d080c70cea037c3998f7b03923dfc060867d09de01840fb82d70dee1acc201854d1182001429084dc83ef168409580931cc20c742dd41c981ee02dc7bd80c70cea037c3a6874f03ee072416b41f79ef23e1c6ca91050d2613a40308f7519ba010445541c9816e03dc7bc80c70cea18141219061044e50e476084b3079503de33a90b901c6243407b92f109d614c42838bee81ef1d3c4868e0f281a3fbc4868e0f1f521fec57640c19f0e3de47bd8f7f068619f440540b7818e1d3c06f86750e9a02dc88280c107ca42e40e484b301ee0b0c5af845d1fde141464f83ba81ef03043a780df0cea1d3405b910507ca42e40e482430e8e572483086051d3e2bec28286f50a1a07dc88585f501ee04b411241f784120854358835319ba366a0e4c2430e8e57243a78093193e1bd4a5f40c18e9e1d3405b9105017219d485c87470a920304121920b27ba031606281c9023a12cc0e68e9f0a1a2bea0e4ccf108ba12cc0a58fef05790316905812b046a0b0c5af845708ba44440628fef029633c2062c1d91cfe3a3a060c6750e9e0b5c26140b78182146433a8b170e9e365412c80c50cea4f7405b40c58a921d343a7879115d22bb453780c5132a090c9ee8ae0818303041dd40c78e9a1d3c90540c18a321d3c6ca80df0e9a1ccc18e90ed1ae21a4c060914f228e43f48a2867d007a1e12060c74d0e9e14646ca90ed0d26054418e82590cea031c1f080c1144207dc0e48569111e1f5c53f82508183030452080c5130e25fc46f89748183030406489b7137625f44dc817f28f1031e6b880b901be1d3c3998243018e0e2c064902505522d4487a84ef21ed031e05c8a411442031c81282a921ea43dc33e83c287cb0b5c33c43c389de1e121ddc09312d601821d5d18b1c42292206fc4450a3e11143a780de87170e2c1c8c74f038642e46ca8afb0dd21e743a38b0329e6090c17382c301f60b745af8c971ada004400e8d23082e35821c5c74f1b2a1e743a3837b9606546a0fcc09300c106460fc81910af90cde31986eb1912096219ac337066a371a1bcc0431bd50dde020803f1a5d0dce51a836d81260fb21a8d3171bed0d0624395750a6e14fc64a4145828a444a19dc08b23bd052e0a58dfe86432c542ec430b87120e2c610901310110bb613a8f1e82df1154176816f28821d7c9c690a123b609d478c4307867e0d046e342ed88aa140c909416f88aa501422a840f0afe488c00884410a064f843af93a72a8a0c1c0b791dd04ea3c6a0b7d54508aa4e9c3af93e1081e15fc91180110882140c183903309320bb41858f8d0cd249ac0b791888617551422a93a70ebe4f84207857f244600442208503060e479493c87ed11521fc43dd87eb107e0ac417685830b3a40cc30286690952129c735830b0bd60594a7f8fab0cb2130c9a7812d083e147c6e5934709c229ba185c27523910c1e7a590a31f9641cc33482ab21250bb61a283411ff10a9e153960882eb248c0ba42d9ab120e8215ec4df16a10aee9838352851329541304265864252920f4c1271ed906d613a906c80c33f047fa8b9f00c106ae31b86ba831f1d24123412f82b204ba0c6c03d006e010c72d418983123d34af541899d2a2f7473a417598ae2902001c37f00060684082903b028b09641c04065803e564c0328020824305fc6eb410585b2023c17840df8f3a482a001c00306fe152446c851f14da1462001d11301be007c46c837f05b203fc17382f10f3e192c123871f00061d6403186cb06ee09540c7400381fe1e7c32582471f2a0af412a8003240103fe9eb81ab0a75037e88988d905b20dfc07f823f020a037c64f836f06a1037e00f8235259e14ec06f841b03da05b4754410583860b6407f87890486478a07fc8d906fe3fb41bf88d905b203fc35b810502420db444041418e8a1d2c123412191b20dfc6c18518820b345c46c40ff803e08d4967875927ae3f1c07f837b06f233ec0f695dd083503fe00f81872439037e008801b2bba286a053c1ff27f5029629b80ce80cb2aac30f86250b160194a3b4071922e0f4c9628ca280df0a24178406b8576090c1fd405d82b20574518405981862722026c9e31e7d011e2838516802f12ec4eb400980ba12e402e93a7009a1c2c0048b9f00d60ae433782e1008e005c3d0806f00b235ac2578105072e) (ReplayFast.packedGroup 6 0x372cb068a72813f19d401084b90a9219bc00f820b041a145c539857f2c1a3f5c06784ae81231e7425c82150dce024410582e70a2e583490c809f0a2102460d0879d0cea32e425c8065042a15fc2c48091081e352c337858b0a9200240e08733043a238c2e7842503ca4c1c28b82e7051a3cf458a81071506048c1cb89311a4e41ec733831d084e0464269421dac1a3daa10ac2e70f3a19bc33a84b9043a007c0d08cb900ca11a43bb8009042a077c11d8245295d08ee1668cc906a63d7a10ac4b9020e19d4337823b1a6e089410a824582de16e211dc107295e2f146a28224843b0684010406583420192037c06f2bb1085610a93c2840343c41548f7683e7130c099820083771b9434e41638b220c4414f40f980ce3002063c5ff1d8501f611281470375019e0b1812b0386019c11d862080cf091416f80670a2607cc0e180c717f217c410e825d04be05cc07c87a3025a0f92033c163025609140e180c717f201f416f806680fb058c122821d025607cc0e180c717f2146486886eb05be39e412f84e9003601f418b421d8256058c74741f383e6031e2598163048a188c31580c70f3a1c546ca86e7003e30ba063c245043a41840e18605018e0b7ca8f948f2586224445c88bf12522b5a063c245057e09140b180c705be070c22e821d20c2188c22286290c0a248c242922518ae3a0c52f891914c109160e1863302c6031c095862082eb07b40ba4163887e0a24121842f054a091415d844724ea0c0c152842f048a10fc14482430576111c93a81630966489403e8d711f763d440e18a9115362a4c2f083da82c710fc1448243085e0a9412282bb088e49d43c481c30e9a058a223c3a10eaa024cae48a3d01890aee1528245087e04ac3a38725057628f49f542bb887e0a2493a82a503861c8c3bd90b9085e14640c584571102568415d428983860a94a798245087e090c1cb839f0f12111c3928723025a0a248f14447887e1e2461b430383861122122c12b085e0a9421f82e705862d7c07d81c3217253cc12193dd088e35c402b844b048a4c1c48e8747039a30dc69b8789278a148c1818a6e8897015c173823503860e841cf878902da478c129823d1d51111e21f842f054a090c0e1844708933aac5d74447825610bc152843f05ce0b0c5af80fb038642e412193dd046a1e742708245072e1394abd90b31f7110fe15281c30c6510be152842f0e86070c3a7878b1886322421ed2070a310b8e3c482e2885f16cc0e1801f085e0a94a348b9318fa1b32152c45d054910be0e1845d08a50fee0e18a3513f1030629d80c100410cd6b0b827304e239ba08dc11b1f690c963e294c0861f4e84a6042cb8bda51ba113c335064907762a981ff12c1075e0ff8552824347843b2812082d31d142a741099fd63cf2070caf7256e2e2a02bc44700ae0366004851880af111c28c812703ae0774473871102d2038488785b901ae193c389804b103e111c00f81e30a2e0c3c4c88057279a399416591f31b5e089c08480d9247e4b2a165c01f085e12b4a7d81070f1a10fc165430f888e1c440b480e1221e16e406b870b0e26012c40f801f03c612fc1fd816b187e1cfc18789e709462f82187d4fb191a3dac18743fb81c2075c0ee88e7097e035c0b487110c9e1c4c025881f03c64f3473292511da6041c16582b907f50b2e4ff8dd081c3111c0258f6501c23a841ca91ac82d3111c33a85190e261c443858b1b23ce50340b4801f03c6075c0258243087a53cc1658bef0de235b48f14447803e012c22486370a1602ac22392190972112c2244447888e0b9a225c5131be5112622381d717de3a82223c44901b6130c3f284470893012c40f8513074205ac2b088f8888f00241d08c3f0a35110e73696071e3d110672b82c0887f2f84b174333a0f61ab4199894887d708cc4d643658f3e0faa16dc36505b505160a2941c887b189c3194431842616ba206c77108190cd619a8c74842f085410b40238026008a127c5c7049d018e11f8062820b070c0824035808600d21f0c6230861082610a82088437086c1f0443b869a354221bc01f1e2d0cbe19782f081a3123c0684433803e4502214d1d5048d109e1568962836f06dc6524425842a38520fec65d03f9106ea9b8a22882f030c37942db85b6341220ac30519c510363be8e54880b0dfc86144039c9e33c2059c5f901650fee00f86ce87cf0c7469443e59776272a1d9c985150d082610483b287c3082c70943cb99de2d7a168cf55284607ec79d888c853b0b4414e8721048d0f0e4bc8996877f1e54a2e439181ba30fc0ee8e6487170f5c116860f1d661d9c8984343917a485219cc4f309fd055e520809302ad0cde3cb8afc86630f449bc4299a86e070c03182988647117428f43178df61882185c5890bf23e720abc15700c10abe18b842705660abc77a4023804602a46c7411f823e0efa057c0af05af017c16042bda55a0fe2152c78102d10a8e1b38224851b2e7c0c6845d173e0a349f0818d831a2aec74c80311e890a368f28f2528823cbc7a280391f89096632586470c92525c80642518026006c4778b008483144c1d04227887e144c221420f838605a4060406b816e01ac1d440b79fe202da002ccdf05420014aab41f7825a15920e4caa50386263a0d5c79d11b60cc41209104805b18dc016873f086a2424257418f87da))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc096811d0386051c4a682df150905de08589ed0382144c0338445024e00440958151210e023c0bb8103072a2ca40234103831a57dc6e18334818f040c8f780c6820742f409581030da21aa41d081b4820742f4033812707420ea400c8a84818f04b408e842108ae019c008851324a2031c0d0879d0b72376c21980212a221c52063c12d023a2d44289812711de007c0a884b300ce04ac06382e905be0b0430c8103286a3a3c3f192eb128632a489f4103823a144c22b84b300ce004409581c315861c4c69f870b072e040c48e81cd10da152c1b38e16818f007c22b8067025a049c00881c3054201ac35e87131a7e1c2c7e8839716063fac063866d1d7d05de03382a1024e04ac035839519950536289818b029a05ec46c806702a2049c008921b02ee2e0c0e187dc82ef049c00880672436070c8238694829b05ec0a889ed1c3a0e240cc87d7111e2d6c2b58b5681ab05b408e81270972001406a411b8b96062c86d8224809327540438a8280531cc41a94015917e36245654013838639dc5a4401188ba147c0a6812b27c205bc88784b901fa00441cb812d002a004c88c8425186e15940f3812306ce3ab2009c4b901fa05bc0a6812b2a6a00441cb812d002a1c2c38993e100ba004c014849d06c23ada014c14d221e54d49f087130e16004409684b901fa05bc0958397002a004c15091e50932042c0248b43005248ec6e8836706c215940ea80b3212900a602e9191023639641b08275005101260958aa106c23742009c4b900262b9a00ac4110e6e00542c18517041e2c52009c12b072e01740e18ae915ea37442f18367067602cc2b24011829a0e54008814d02de12e40e1812d05ce446490c8425186e335c00991e3016a0d02009c1d902ed00460a683950e26443c09593e123ca017425c80fd0932042c15081f103ee104439b8011002600542bf85810b0609848c8923b025a083c024822107d255d4214420f8bf613aa0fbc1f71ba107c60fb8eb6829b04ac0f8820f029a145a107ce8f03ef0b7c68841f18a2e05bc25c80fd03e2486432a9223081e0044009857f0b02121c0958e8f025a0b341309255162a14e441141f1829a54d40e1851f2446103c6ca8011002615fc2c0829b04c6478a0a6d53502de12e407e925503162c540a6869b0a3e13ac6ca84af0a7207da0ecc57f081d072613a8ede8357470c0a1c08b03e1040e0a1894c81f73f347fd82770885011e0e189ed16ae25745ac4005a7c205440fa81cd0a3e145c0bd850b031600142a5800303421e74023809f00d601747168cb90d7a4ba42c9409f83862a444ea895d151d011e11a8019041e0b7c1cb8e2d0862513c21b4005839a145c0c5850b046a04ac023851f03b235f42518533186e001416f8c331d1d00160e685170a16147c0238d7d08fe128c2998c37003e145c6f281cd0316142c09581f527c2070c04f83811fd600144a48a82813f027c173807301f648641e5812b0682147c61b8e8e81f7027c0e191e30c32181c039c1c9024e104c0e4911908760b9c16180fb038612cc08183cd048653cc31982dd00e606ac28f43cd846a1284259816f1236145c28f8b5f0a16140c21a81cd12864b4c7cc91ef229231bc0d083cc8207072411a82e701f61084161891b0026006c8cc81028877072422d845708760b9c16180fb0a2e2d7c2858503039a05bc48e441388ae12e20e4c2f108ae072425484b8839319bc22b81c90876015c28f95bd0a2e142c048801f039a12e402e84570a2e140c26d851f2c1a12840b78d3f1f321ca45a895ff1055072622b851f2b7a145c285809108b60bc432c80090cea44142098e8f2a4e1b5c17c95491962073479e834b1f3256540e48a9711322a8c5548b8d13d9040e0818c4504490c662d5824882c7058caf38318836b45e40da8ee688971244592444987da3cc42e944479eb2433424890c8887f11148a98e7b25c50cd619a95da885f55fc5764427806a09221edc3c3122224b21e5c601214d0e661c18a38862f3a147a0431193a205640ae8a328607049c6ce42bf8b562f9215dc63f253a4e1a154c3771f890a9677c8faf1e010a36078861c85130d24b154245a7ae1dda11fc29f05ed01a6034839884771a0c9e0421d8aaa18cc7d94215aaba044a105c2311a9d080e16082ea82331c4c3d1405d8cea01748f340dfa21e07b2067c0570125017603381c31e92037c02e81c30486033c8f182e70406173464f946881bf070c12180cf23c634dc02e81c30486019c06791e305ce03ec09682250c6612e4ad38afb06d2586a02ec0670a3e070c06780df2b9e070c06780df0486478c02e83950232070c17382c316be53cc3b8877b003e098460290c50b6a0d4c7ed8cee81bf18bc621405d8386090c06791e3072e0da402e80df2b8d017610580670386090c06791e3072e0d8408c90f307da2164173820307420b0c00f8b9f186e17cc61585b507963ff483d89df00ba2d7a105c1190125048e51e872514d5046611a81c30486019c06791e305ce03ec1618b9f0c6642e4a79823f1a6e08940d781b32a9a049c25c89f306d22bec0f692f916be4c1c48e40cf80ce027e88c84b88123130c032c1a10cea1d640d0879d0cea0024337806501220b846e590e70e421c7c04f81a10042372c25c85490f3a145c067842503ca4c1c2888b1508620e5c8968432819f) (ReplayFast.packedGroup 6 0x19046ae8b42829b402c4ed8bbd157d02364e48a29112628fa009c09f005a070c9a1808d02d6004c0a6808714964f645b74013813e070c9a1802d20c202342b7888d253e0dfc40d89f91496004c0b681910aa62dba0b6c1c32122357c28b408d834605dc2598067005a0234830809f0386066440d83f905e60c140b641998022070c5ac819908ca0c0a0d1c4b3013e070c0469343005a41841ca856f11162c8c56a85e716c906665c48ad5149621945b24177825a023401680110256070c5b7855502ee0e543b987110e2630cc7128217123905de0338127002204ac0e180fb16b105b69a1856f11162e245258b37103a317a0b5c1c3169102360e1816b0966027c408812b2a3e05345c38fa100264e140468cc482d7027c0e18811005a004409590612a3e2e2456a8a4b16ca190c07a8865093e119420c816b12922d240338b590aaa51920b5c09f00e6070c0a68b871a7a222c9528b6500ba2b54164827d05ed05360e189f8813f00b40958c6913ee027c2598b470bc6021c2aa8f1c813f31a45c2879313ee00b4524809f00e62d8c31f814d0c0a01740338b470bc6021c32f88b71166212c952881d089e2dd40b582df18c505ae8cf9255246e2cd20a6cc69170a1e4c4fb802d1492027c03982a1002204ac085812705be0534690816b16c62b4c07a863f0cca200c45e88b3049609ac13692a503263c0473882bb059205ec01e85ef091a08a460d414d96c62b4c07a81270f260044095814d02d63b948ad8f85100609bc15d848d16ad05ae3068b56829b2d8c56980f50c7e1e4c4a789f7129600b4524906100220e548438b2118c608440be922b049a201440392a50bd631c4306881710ce22cc0d181a706b60d7c11d8666815f09bc328409f98d200b45c2879300e629245c185e10a3e12cc5b18b570c7e20bc3068b791e0a22cc45a92a5116255f459a8e3317ee318a046cee30d3e054402e80b080e701cc01681c3024e2adc8ff821c80e702bc04f802d0386418406a838b07ae508c046888d166e20040398b59288e0adc2158b7a81ab41840e18a4b0c1e29046ae92c30c7e224452188b909664bf451f40af815e070c5c440af805a418404f81c3268615bc44888b9015e2d346ad92fc815f070c2598b691ab6362204fca95005a2a145109423112222e411681c315223574958860d0c7e4bf454384b312a102362c79423111a4a7c6d982ad075d01ce0e18d5a8093070c5b788bf16bd00b60168073024e023c046809f03aa04ac0478011015e0124a2b8a84815f04ac00884b3150a1864235409f805a023c0398127011a04ac11a81c10022070c05b8a91013e01242598a851f9a11ac90d956d0bc209bc08e82e715122a4c22387b1031a0b5454a8bdf0c1a45b48bd409f816e515c7728ed91cc23aec173803d0bda0b0c813408d8256070c0338243016e2a4402495c1150501d67058a9280e701cc0938235239a33c40d984b51b3248349a7804d087a2202039c1c3005a04ac02b82e705862d7c1a6816d02d6007c046805d046a00442dc807305aa01d43ac8ea9123a046412b82ce80eb01cc01682e702da007c0b58953039a08f406a8177073d01ce016812b00ae01cc0b6801f02d6254c1a382352c5601d40bb809e811b01740168235002204ac0e1808d00ae007c0b5816d069a0d1c4a982e7035616e447e86bd029a4aa405781eb23c658ac3d8956d0376087a0a6c011025612cc0028049088502be16a8057255207ac11e956d186e0e7a046c12700ba00b411a831d002204ac0d5934725d200440958cf127321af46d382e709662a0c35682c31a4e4054733402d846a004409580db005a366467881b3011a053402e80af035505360168198811b053425c80db005a33c40d981ed1b324204095811d046a023416f801103322d4422084b5099e04a47dc414d81b600b467881b3046a4c2c840812b0022023416f806720ea06645a88441096a4ef47dc90ef02920e7ca018518813f03540e6402d813e047406d823505be0534016851f01aa136c389840312860d42016c14d013e04ac00f801101b6448c08e8235011a0b7c06a85170806250c5d381b3295a391c01684b8829b027c095801101b6448c220851f01aa145c20181b3035e007c0958e471e5a040ea928e8e813f115c04f851900ce007c08e80db046a0b7c0e182f702064bac1478de4820712cc06d823502560b7c03381c305ee18640088519210e1114891811d011a0a840e0810b03b200640a687a31c724c5c7cc8d7f24fe040a0ecc519046a0e7c190818b080623842c8814a813f019c09580db05be00440e18177013e0bdca5681aa813f04740938235009a4bac9a3894301aa152c2598513061901363c4818d186e004402e8d3f03b22814391804d072a1e74363812b024e047409683e5123a3ee40a8809f09661534ab681ab02ed027e096812700ba0dfc09585170b2e367c0bd82df1996027a0ecc18d00ba1c2c0088d3f003e333465b84572c1a12e20c6c6c7018224f2026c1c316de2d7c32087890e161e74008812b009a178c0c68b4509662d4476381270ca101360268b6c831b070c5b7870b04ea178c5a284b3024e1e743c480111d8e344c441817780ce049c0bb818d03322a140eac08f0751066600c9074831b049c0bb851300ce04ac3888713072a06341508cca831b2d44008812b1f72)) (q (ReplayFast.packedGroup 6 0x49c18184471b1602da012cb87004a2c8a04fc4f716b501f6000839700ce08c40288001038601f40018399224a4b0c446929f03a6531a03ec0510f3a00b400083bb046a068465c8127023a0c4c05b822700e306843ce8cb9040a10846ed88ef24a20084214829d2779019e0e18a910f36019c53e838302fa506ca35406bab2606841dd4067800256540e18a9100d62a0c03386390bc6082a033c06b1506070c54882312586222c40e888f0fea019c3cd805124ce4ffc39187250bc609ec6628a8d15020cb419f928a80d7070c54880670f36144c54589551511019e0e18a91046200046f08a930bbe2a0c2598f63150d014602881c300ce38740358b571ab62d745ac8ec5265101ae0288a8480cf019c02895fb1509019e028800115d101460168001002204ac0e1806700a229dc0358a6f024e0c0c7c280b7087e18642598ae680d70144000807115e6023c035407180025652028c067005a0144038807d0c260f4c8a6407d80e20144033802d002204ac0e18d5b024e0c0c7c280b7087e18642598b4c80e352ac00094b500e201441e9861304621d04024407180a20f4c30981c313ee27e40388767264501c603886af13e10146000959503862a440288067005a00440958ee5024e01d690d8275062d019e0e18075152200b4008812b024e01f404f84b90286019c25089b51529027e222806780fa049c016801100ce050a03ec075024e070c548802d002204ac2f191c300cf019c00083970dd601d4537812d03862a4401687110e26335c54a8a830c1a12cc64c848513ca23bc1b1849c80eb00041cb806700ea049c016801102561bac03e83671e7a23f4553407d805a070c084837c80eb04b408e802d00020e5c59886bc80d7070c6ad802d000229ac0938f9301920354527406780020e82028c60d152900de01b8408809b046c28b402d809a0174016824300ce0004008812b03864eec319958b05be434428b805100d61d4c86d83c080d70e041f3894915cd014602e81c3009a18cc0958102809b00b403381c30f3a12e402680f700ce01740e18219241501363ce805d0c4618ac00f821922f900b6033851e80030004026802d00ce240a016c04d00ea01442bc80010d8e0e7c0a4806b0d8600b40088127023a04b416f94fd0a3e115c1908e2b028e083c2248f99013d0146026800100a212cc4814051824e01d4000804d0d8e0e7c03a806b02560044028804d003e00040a486c30d8e047409682e70a32211c0c5817304a601f204fcb5113da05645204075824e000402680b1120612cc04f86190d8e3cf403a409f80d60d3c00f8001009a1b1c0588519038600b400880c1013e505c46c90eb014623d2060c6c70a321b2c3c487450e96153417182470b12180c37a850504123e72058c06b0002013436186c70d961e24016801f12061464259834f0af2186405887450e9615341718247036e0a4437a831a816300040268903096615e430c86c7002201ac04f90eb024e3e6204fc011024e05d2035c06b000201341a6802d218a0d2c363812b0a32495461e406b800201341a6834b0d8e00b404f84b30a3204f492a807511b201aa057c011024e0c0c97480b6809b027c0588127015e0004026805d004200b409581c3096621ec1cf80c115363cf47f58dbb1ce50306008812b035502c6026805d024e000416f82c10eb200b4095887b0a9a0e7ca4280b1068e4314912829f0b12097cb1540af824e0004026805d005a02bc441851e815f0004026805d0eb200b4259887b0c3214d41cf82c100021e240e1811d025a0a8c8f1407384de111a026c00103860d54039804d013e019c25987590f1e146403a806b1e7a2364051cfeb1b0501d60e180111522505c03a8a9a813f0004026851e80e701cc28f812d023a049c0398001018200b403384b30eb20b0430c854d0a32415c11285311101023630886e080e70634000c07305be0002009d18f1715000604f802d00260004046879b20c215bc4478891119a22e405180af15ae19046ae8b5a815f1784184876b04cd028e5c5833715b10236016809f0026000403990610f360a84008812b0ade224445c808d1c9a0e4c56b8b8b014604bc578408d93b60cdc4fd4001811a00b48308013013e004409580af0c8205340008d5d165e290405189ec800319041bf90610f36527c4fe8a4f16761bac44981a5169a12cc5b480f5000215ba0a6c0af011a0dfc009809f00e60a84016812b029a527c719854d0c410536830812f8c8235741d1879b0ade353c445826d254a21fc13f935d058e07ec13e88e517f64e0c5aa40af811a0dfc01690610026027c008812b14522b644ed8387157e028c5608d5f1c662b3c568858d16bd028ea11888d11624a7c1e7858f03a21c6c0d288210f824b6c30580b9074e1f3c663408d813e004c04684b3005a41840518ad91596577c56440a3813e004c3cd802d20c215bc44888b91116217c952808d0966019c03982a1002204ac08586412526360409380af014627b2057c6411aba3c2c5b48465015e4d72051ca4116ba2d3c432922126ba0b2458c824b04de028c1ca93ed1aaa4f64225408d813e004c3cd802d20c215bc44888b9011a05ac4f58b4d158e2d140a68641025e38146bc83950dd607140ff800082d71e6c80589db16be021c9ec414d8f3641842b788911172223c3eb814d158e) (q (ReplayFast.packedGroup 6 0x144112843121aa333c9f8404d838601240028119002a00041cb812d023a013443682250306062c16f8517096625341b184310a961554035870b1aa20044095877d2412416437c830b00ce23bc7dc8d3915d9013602481c3000a046400a82df025a0474000804d028e01d425c8241129901d609680490386001408c811d009a0f94093802d002204ac25984a31f3227b45ac8b43010e178c78e404d802a000400283970092070c08c82df025a047402684b30a2e2c54a0184a71415013600080051aa2049c0168011097201347cc8b5119de031c049404d897201ac002870b000201240e18119025a049c66b80671306081c49c80a2800b01ac00a82df025a0474093802d0002004403a838123de303c37580050966144c217804d0e1a01f45e3809509d2023c7cc90670119023e03a8049011d02560358015000201d41c082df009a1c3402491ef0022001421784b3024e00b404a86ef0426086c046808f811e1552046d28911de33ba03ec04d0ee2004400284b3002a000403a91ef07020b7c0938049005a01f404a953f0dde06e4109821b0a964a2203ec015009a47dc035870d0eea001422b800100ea0e043758e31025a047460782df005a00442dc857902c6320c2e8404d800a01ac2598015000201d41c086eb025a047460782df009200b40e1871512825564ab18e790cae2c0c1da8578800b01ac00a800100ea0e04096811d181e0b7c04680051b2a4dc4581807d076e2832002c011024e00b400a800100ea47bc0268f99097201ac1c086eb025a047460782df009215540029081128102360088127005a000403a91ef009a3e6425c806b07021bac3ba859301ca145a026c00100ea12e41c0812d023a049c01680110256128402687b111d501f60008075070204b408e9103044901d60938049000204ac0e1807513da2d64ae18b4302ae031c38e4075824e0044016812b00e701d4a2b406b802a0b7c0968127009200b400080110256070c3d183a1222601f4259808d00d6486ca2b91730a6a55b46828072811b01f42598445002a000488983a1024e0a8401680110256070c0858b59011a17845ad408d9f06456477195b708be027404d91650c3243e203ec00122260e84093802d002204ac0e18fa124362d0c771808713d901c6762875c80cf12cc242404da18e2b948f74049800201341d0804d0e220122026c001009a444c00a801900cd01ae01680110605019e00083ba809b012435f86c500ce087c3c1879d002a0064016800103860474096806b070238c4607895f009a144c0388cd32892420ca9e854c80e30e043c18e790b921012033c0490d7e1e7400a8019005a00040088127023a04b438382470e461c940b48cf700d60e0492a8517096632647cc91ee809300b4024800310f6012400091128093019c02484b3005a1d64716841e80cf012425980fd002a00b4000823505be00643ac8e2d072e0e8416c879d081a282ca01851680930054016800100921d64716956d05b200641dd4049897201240008067074201c44f68b510a262ba45a9815d1b0d01c60008067005a0e8400a91170f3a004409382df1bce24446064067805a0044181801500324184024802d038621ec0588b588093000403380490002019c01683a1222e5154012836c80cf00540168001038608d406d82df003238b412882d90e421c9411f40518166419a024c09300c200961888a16802b01440128127046a0054547802d000200445ab80490f563e6497486bc8093014400a8a8f16da0094033811d0002049c0828235005a0122033c1c317022d5c3088127020a000457989f702ba00b400880611e6240242008b47203612cc2a4956d263e0b62012c0010126005457989f716da057480283ec802b005401289ec8093073435e83a900e2536c1cd4025802a27540e189f90c22355c6d6863f112227bc45c84b325fa27aa00ac001002a29bc1188ae90386000457a8611011a362457584b30bc62b9a00ac23100a200b4000801100ce009403e879d0dd6027c00a8235020a0684093811d19724b0c44787d700920574625817b044a06b40d78e2d141a085c6ed83ed06561bac3ce8f3305ce0a7415a820080932d443088048802b027c03e802500ce08c40288733005a0004961888f111621dc952885f0146048c1e283d1003e438c9338a450d3e257c14b896b09f6290c00a8a292aee1fdc16440a38002024c062409f8462070c04f8b7b014636ac5258863253e22342b440a380a201f43ce8067005a070c08281a1023a32e459b83c516de0574823817b1bb60fb204fc05100fa1e740168723013e06843a8409f838600046d5837280fb00940288001038601f46bb8b871a7a223c43e809f16f6028c6d58a4b06ba2dba051c1c3046a314c0d9811d098a0894450818b16ed027e0e1807d170e34f444788cd000235dc0128067013e2ddc2688b6e813f070c5c391bd013e047411a80011aee00b40c5894316b20e84057409f8002070c6d58a4b07f6161203ec0670462014400092c3111a4a7c03e809f010e08c43cd80010bbe3f9c662409f84624b0c446929f00ce0144000807d014612cc04f80b18db62d6a04fc001013d028e0008b43013f0e84051407d800642f40e994a6804b019c1188001038601f41cd8385004a027c051d2c3112222e4016801102561844772866304de) (ReplayFast.packedGroup 6 0x194004825b073e3a3a031d5d700472e7c3cf806b0cea4a5c0ed81e303c2070439981c3003e196401182a101ae03746e582e10572006484380092086347c034874500c63414337956f013e050403e8ead1d6e24040a785730972229c45688af088a48b441d87f3105a023444380a91f920a1c17d40a9867e09a46248fd4813f01ac0f081db0f3e008c17080690e8a34140e1806301ba035c0f18019003e00248218d1f0cea372c84382b905424a5c0e087330cb255bc7568eb7120217b430a88af0fe620b4046802f067e0c9c7f1408d884e0f741d282fa80fb481ca40406980d6008c06e80d703c6006400f80092086347c33a8dcb05c21e7c7168069097212a4755809c80d319d40358e2d0f3e070c258845728220272011c2e70c9601f403581c305fe078c0f0867505321e7c004808d1fba322c0118a1906ce01a2046c00905ce192c03e806b011a30e41b2836b1a3d023603581e3038642c403e82e70c960024046879f0cea576425c8457013a018cb15409d8b7210da046c70502823aaa03ec06b03860bfc3cf8675252e076c0f181e105ce443c3258e8f160a023400180610c1257dc54484f122d607241ba406b8cea273c12287230e4a4a3c035807d0006006435c8609221e5194542407d8386330c2ed86750386330c03e845701c60b8403589cf0e463a3c12d911101b101f633a81c31986038c170800900d61d64a3692491d1e57cc12d80651292240c889406b8cea1d6403e81c300d6389c4e787230f3e414c1a4831d01c60ae417082a1023e330c122928f125e027412d889a813b500c06c407d80120e82035c00907422e7c33a87590386091418e944900d6372c84382a100ae3c548d48063038200241bf89cf0e464a3c9eb80b90e660e7c1be824b2be612bc25c844500fa034c4858cf5084d01f60e189ed133e19d432c808102261f0c3eb87f5033609e41bb9031054901ae33a8759139e1c9412286b90386018c004801f05ce0e841cf91390b85019e3978e3680cb019c0328001133a2d1c0358a8313d6000c040809c80cf01941bf8001133a2d1c03589eb1e46006404082e1169a457c563406593d601ac04f8001133a019c5a38081012a2d2c0328b4d00fa045c3e288911d4d01f6000899d01de01f204fc06b000226745a38a8300ce27ac04080951696019404ecb4d0f2a483c5a140959d2634f203ec2e1158d01ae0008a3f133a27ac040806b29822d0a035c9eb147e2d1c000899d0f861f143eb8891284634f45a68b4b24ea0e345734067845e27aa02dc0910a3d015600084c280832e9c9de9317186d00de9fe8bde804f009c01b849101720abc1258aa5058209f41668add000226ec07782c5100e1f1c08b822f13d900de24880b9055e00f401b95f3150900de33b866f07fe41ec76a94350bd617b47768ebd1c36017c16687732509009e24880050b3e113435a8027106620dc3d388a904ea40e4a9382cd20de231c24c861920e220d415082e6800b027c8a58005173e3bcc01b805d233601048c18491000224b2002cb9f006e02e404f914b00ba466c0a290770082460c24885a9000211144449031106620f441b8ead107e1ef4454805500b646340338095000a12c430c910080cf027c8a5805d233600dc020918309222e7c31a8ef280b7124401e85a9013a54042df80bd106a1fe438c822b034e1d5a02ac09f229601748cd80370082460c2488b5080834d5c01b94411de600c405c809f229601748cd8dc507da01048c6808b07e602742f59077028a08e47ad919d068a22ec02d94d527021fac3f8810f021a20fc02a87bb2a0211dc2df81a70c7e071c1a14041a32a04fc0b89192806f3e440548001013e452c020807507da01748cd910f230616a48ca9077024a101c74691931de6019c27880371072228c03e919d068a01ac3098b2c80fb000404f914b008201d41f6910f230601748cd9195024a464c2788e8d00ce101c055957520ee01f4ae48f69145642d418e869108da3ab2054c001013e452c020807507da465488781252306464c2788b5080eb015c7d340418082443c8c1404180820ae4054925f00e9010604f914b00ba466c83b8f69013e452c02e919b011646545a880af07da1ecc8ce8041220213c48c9812901620c748568fe881630ffc04f914b00ba466c15390310cb2538483d40af813e452c02b813c81471114ab9907a813f2e7ca174095931e0b04047c2cd05dd0236612807a80fb000484e804b07da50d415c80e30382340c8c185b102521c4483d807d232604dc278934b063a221c0318ac280fb0ae400080e303c2076c17f868f024a083c88f933f0a92160420d407585720004858807b1d5901ae346907680cf11140f7907a80ab015409887a4802349e400887ef0af60582028c0c327ed01364628fe5089a4682024c18f063e018419f83292091011e15980d0805b000417740158002347c071401185621ce415f4005807a2452000c04d00d6001402481c30232005416f812d023a049c0168001002204ac61b8a0b008e15e4a7e85ff03561f8c1ea913f1c7d011e0968001023a01240e180050232282c035801505be049c016801102560144023812d023a01240e18005023201ac385801505be049c01682251bee0b02023c005002a00046a8837f05be04b4095817b0862011c0a88d3915d101463858d0f19ae)))) (q (q (ReplayFast.packedGroup 6 0x7e1608f3d0356007a06dc39500ba00b4034800100d631746b580fc81230244013805d10f5013e0668123019a009c02e90e322661c7c1ca804f082103360668027011e438c2898b0721a20dfc01087251c5a1e746f38119173e036c011806308ba046c08f8569111e1f5c4888b5101923bec328815113da4bbc5a9411f93ee01f45ab80810ca1046e08f8aec81b7009c04790e321a201a409b8dcb0236009c01680cd011e438c86883970e3e115c06d4137811e009c43d40cd804e02443ce80d6804f033436381a1004e0152044c089000d04d65cf8eac80a308ac02841338f2a483a091c08f22a1046e02e8d3e8207023c3ac40ff811e4a3207cc2ad04c9037633a8bda81af023ca2640d5811e4e3a064c635008d031e2588da8818b020c5c640938cee0dc2044c4c70111023e33a80f900a901b694081fb18f5009e01385550e0e1c440a080c90c8a01aa013c0930e22118c4b580611d0e09dc80c401f93da0204013401d8d8e14640118069011e35441a486c30d960d3402e8a3b01ba035c15c80c518a6007c00e80d500da10d421c8d1f2556031ca7294490c050356629811b0a221c843c180ff0c06347c08192aa818b023c15c82a100462e7c6a883490382017464590870d8e1b0c365834d063a1ccc0628f15289200b41cf812305860954a7285e927d603541ee8825105248b43f78283084e410206ad3eb07be20a43f7842720aa0e9482040c59aa21b0c04783490e8a052c3a581e105b6211c09a403586f200d4154408f9aa20a0404794df06921b1c36186cb004600b409b884703160314169825514320354a7281bf02660f8209bcd51026b1b1c1cf413388fa01aa047cd5106921c941de943707710006000808e80b7000402d401f803e2b7a098c001051904be0008988825b00041ed412b80020f0a037c00100dd02460008090825300041f54127803e3212015c0010055048e000832e823f000453d411d8002289a08dc01f1fad04660008f22821f0004533410b8002323a084c01f1bc9041600094108207007c39f40fd80021a6207bc0011f4d03d60008d6281cf000485840e580025362071c00125a1036e00f8b1e81ab000462c40d180024612067c0011c41032600f895e818f007c07340c5800208da060c00111e102f600088ec816f00044ca40b38002262a058c001133502be00089a0815300044ce40a38002268a050c0011355027e0008998813b00044c0408d800225ea044c001134901f600089a880eb00044d6406b800212fa023c001133d009e000898e801b00044d740078002269a002c0071dd2001485b8ef4800b3bc40038ee9000a398c74b935708221cdc1f685b7001a324c777804700d5001e0028e63286a3ab402e8ef5004e50d402e8ef51d5a001473180010cb2001c0478ebc800b001403a807d22263b5a03ec0750741001618e800480eb50d400f8e971d5a001418e80cf07da0d141968ef71d961c3c384869106c225a418a86d480d704fc776406980020bc2003c0010cb202e4302827d05820bc2002c0011d2e50d4756805d1dea001c034806b05860b3475e800500ba3bd4469910f1cc5001602e8ef511a6398c00285a51dd2010c50a81810fe23bb441d807501463bc420483ed09e20494777406b80ba3bd403480051d2e1694000877300d6398c93587ed115220d4776807d0cee19bc123805d05ce00fe01f82c080fb0174047820280d700041778d5300d61dcc02e8ef500d219dc3378247221e3ba4a1f848b1de24764776406b9dd6443c633406980ba0abc23c8e90807f0a54a7e4007a86a017477a80051d2e169475680010cb217542f0808f1d923af4034806b05860b5401f8af70112023403e92e5000e3bb41f783f11dd219a4775408d80ba3bd432e865b0b4a300c0bc871718863bdc871867b03fa2494003408980021efc089899480fb1a0c3408ecb1aca3bba01fd435000a3ab474b85a50cb2178c02e8ef50cb619742ea85e100d60b0c000808f00d2398c75e8ec9007e0e5436b8eeb07e201f4003c5ed04721fa43f387eb0ffe001c18c407d811201f47654089868e0d241f68ef70d1a443c774407d8cfe1c4477b403f8586000402e8ef50cb2023c0348e631d7a300c1cf835706c23b2c03e803f0d0e1a0c0bc403fa5ca3bb403a83ed007e04d417e824880fb00043df8113135901ae000805d011e0bdc17540698172181475e82030586234a031c79f09623b1a022c0810129008e33a879f00d6008c0228c8b271d011603180450046070c0b340638cea1e7c034800908ae19bc0318e8f013a0a2433a80630f3e01a4035866f08ae02743a282d91d1d018e3cf806305c2008c0e18cc300d64eb404440698046070c661802300d61534034806303861e7c33a82b9001212e492482e1003e1c8c6f381f301121b2c7478a51073d01a63cf80090386492403182e100d21c8c0f980891d1e55441ce4069838600240348023017201f404f83ab071e2e0c04689ac80fb070c0348023017201f404fc3ab15e602344ca407d838600240998069004602e41d5807d013e269c4d489ad0bca15c43e880a10db2227a04fc1c30172008c034800900c60b8403e83ab026602345698b79170603bc04281a70bca1f7c7718ea328aa0e74af88f371fd10236042821480fb29345248981010a005a034c0230386330c924806305c2) (q (ReplayFast.packedGroup 6 0x31454740358002192400b87a1001219d41708397007e2c0a015c085010e023200bc0010962147a000c0090c3219d41608001002e2e7c01184b90072002433a89d5016602043378c3708ba55b42214017823200041bf8023152602cc4ea8081012a2a3a000c4b908ba000423184b8800300e400b8619001219d41608023282e008c30c80010056002433a82c1150900060118e8f04b21e8430c80090cea55b41608000805f0194997402b801219d407d400180020deca0b4001800202cc04089d48047002433a8f3d0c3212c415092e900be1cbc6c5809300461c2c28f4023a6c23a3a00bc0090cea01ca00ad4072bf2096a008c0ed022d00265cf8039002a0024008839f006a12c48878675002e0da41b3802b05c2008c069833b005e09d4787848b1df9008e2588023020a1552017c2ed01a500ae2fe8092802f443c33a8eb7002e00bc045827504d23ac42458eae802f19dc008803500120e7c258802a802b0024008839f006a12c488780b90cea005409a8eb70cee00e400b802ba53617e437a80d8802f00bc04582b104ea02cc5498017151d005623c8011006a002414080571d560e7c1b3836101ce0464258910f004619d41fb80390056005407a402b850202e401580ab2536014c2c094b88057242c47a83b300562a540789431151d00561698014806b002428f402b81a202ca008c00900223a3c01580e700f612c433b8675007a010c000803503d24a6c02585f906de0124304834f025d010e01180b901ca523c9938131265500f6008802b01ce12c47478677189e17f446c8035800200e4887867505ea09d401e402b8022443c747867505ce0b3401a8dd3282e584c008910f1d1e0b9c16982cd005619d468d82f90dae062c68f941711ea43aa01ac0111d1e0b9c1668675000200d430493fe806b19d403b402b85020046887801105c2008c05c802b1ba612c4072948f264e04c468e8aca8057004433a8e8f2be61ab41998d27057224c432c827104e63bfc02182a7080257a2008d10f00723a3caf982e105720a84011802b131a097c7c481f5036a018400884f52bed00ae74795f305c20ae415080230cea51944a4802b006a3e2468a825d253612c403240359d060042015c0ab005603dc02984a50721004601a80010cea19647d48083002241b4699905f206e417439c82ca80231964048915d00224512048c94527e9020e8ad906b25c64fd2033ce5b091e3a7202dc05b09724ff40634063a6ae037a01ec08b078e09c48bb403b973e00060008ed9007642dc772403b9d2a00f40318e6100761814adf85ab00023b64773806700c2062445d87eb0fe21fb441f87bb11523b8c07980831d76234c1618ee11aa63b6c2e082231dbe04fc76e845d02c9020e30295bf01e6019c0308ee700c639842d582cd000a0aac39c81cb1dba186c238406780024d5c76c40638002443c76c403d80023d6c76c40018002023c77240019dc200040fa803c80030ffc000403d87fe3a5401e82b1000900f600080611d1e3b8474a8ed9007a3b9c3d9868d0916111476e9573129100f674a8ed9007a122c76e81251dbe13c417c89491c86001201ecb511db200f476f84f103ea018201ec1f51db216a4030803d197a20f43f98e950276001201ec4451292140c28e8761049e2f7a000ce8f0c0a00f432c8001058201a201ec60528ae39845078ed91d2a018c75d803d0b52549c00280670ae6185c93287330aee3b9c771894906b240c437b904480cf3b64456883b12923122031c03d0b5203e44b282a703820c740af81f8808f0fb44f08004807327b40238b570466032401c809116b643ac04a40398192011c5ab823300722d3c95f87c51122011c5ab82330ad100e622b8b57008e27b42588b5905262d6c0318ac9019208cc90c846525862584447889103f607fc07680eb0fae1f14041819d032e044c5a991ef24fe00e40238b57126624dc00f8b5116ba149c0a9855316aa290437f8067265a4dea048c0c913da011c5ab823326c22d0c00f8b5d0f2a03141df8a5906fe47bc93f888b11222d3c375881d0f8a045c0fd80ef1592015474782550122486415e841505e62cbca3082e12bfd02463d086eb0bf2243a041c51300a9018e5ab804711e62d62010c06315d200846d18af3004e2bd43068071016e4f6c2d092c311221f14447887d0fae357431e863b0ed627743cd8083123e2484040921127f602ec05f81ff01da02442898aee8123065c6a084fe81072b9c0138af50bc6277405b8ae701062ba40138af5003e2be43068663116e212c2288aec80bb178402e406395ee27745798293016d017669a92c30ed614f2013c05d15d612c4013405d816e27741178af300ba2be495c88910f8a03c49fc405d803e277405b808115e6277457b8d3d11221f1405b822f257d009e0138ae6809f183424a402795e6009c05b89dd28ba22443e28ae9104e009c05b89dd0106013ca2e888f0fae07fc0779425157a000c1708af9026629ba027c0b7145e25ac20b40278f321e5457b802195f2007e0668123009e0334013879d00ba0e545cf8de721c61d640108e2d22661c840488513289e2c1c00f84570866035c06d802300c60abc3288b51150a3bec17082c103be02b200fc0cd009e0174048944f004e0084716879d1bce2e7c1ca84570866036c0118063003e574c06e82cd0dbd) (ReplayFast.packedGroup 6 0x2db44fb8159000a2c84690817d00120652002c01f170a00d40ac80cf00c61f4c3ea887910fe4a7c09087c116f238cc59a4001802e018454780031492007c03e89f701020074a5a803b173e0e5c00282e5036200bc011923f06c20002017c07d045e2d8c95f87c30fae144c9c58b74803b01f44fb822f0102000c00e802f16c64afc3e187d7032e05fc01ac51316e900be231802f149201845478035011e3a3c0118c3f18b900d6001808f00ae008c16080510caa3dbc1458dd12aea30da017c01d000627dc03e808100862dd401a881911ba00bc01d8b9f072a413c73a82691d11010e2898002803b000c5b6851302a22dd401a88dd117a20644fb817f063a0184001801f00fa08bc0408153005e4e2c01d87d3173e0e5443c800516420074a0c83d90dc500be0178061151e000c524801f170a1e4c1bf8d2100321f8459a871b00861a7c7228038806b01845478003149201f44fb822f0102023c3ed87c72716348400c8193022602e4028401d970a1c6c017879300721834332873b0ed60ce200cc183030e049c6cc4003800601f400c822f13ed00660018b6d1706018403e80350a3e111400c89f70102126c1c9806916ea10b45cf8005003a23443ed87c7014e067200ec9f700fa02040cf839309361f2402485e10e021c0c35386dd07be20942118f068033000c4fb800316da2e0c03e808102b23e3c004c7d9064a00e2001c0350f36000c11892c3111e224446688b9001217841c994ec801300d40018231258622443e2888f0fae147c030895712b601d45498b71002202049fd8009022607fc07581dd003a065a001c0350f36018408c89fb011a23dc47d89f126b201542f088911a6a1bf43e288b90c7618f435086a70d56004449487e724da27f400189c9003255e406180eb00fe01b40aa800e80d301f44fb87c916c500260048b7d17061e6c03a93592af2222c9db840b12c2293443f8ad7017203a40fd80f116ce014c232938327222e2ca168b3880a71954047921900a61164328404d8cc618340069579149d0116119830e806b00d4017804104660134022802880cf2fdc0114065810227aa00ec15b0039018e0bf8159032d0156087805480bb028c04e8e53013d015602e89fa80a3317401140439f520d54010401d82a61bfa008c079002100660618c7a802713544198409099a132c96c4009806a2e0c094879b00322e2c0048a4d2846222c446881d253e22c40098b3928ea15b438d83ad0f822bdc84c873c8027004c00c8b8b00ea2e0c0048a4d05a2018a009c03515ae01d45c1800928662932004c035007201d400c8b8b170604a4961889111723d4c56b888d1162216c00980430f36023c5b8801d16ce041c32a805108ca11fc902867315262fdc59c871b259a1d7407084f509de146400491d70212405a028c655020e0152019c4651edd007601a8019170604a496188911172004c8604019970601d401a80390032008400e8a4d07fa2b5c01981bd27de0cc45494033806a1e6c03a8b39247a46d200ecc53098a006401a8b8302524b0c44788771fce03fc5b8869f09f1006601a8b8302522dc4961888f10ee00cc5268c530a921314081869f09f2006c0a88019003a07b2019c035170600e45b8807507fa2b5c0198bf716722e0c03a80c3006a04a4961888d253e06949ce89fa806701d40618035170604a496188910f8a223442d879b0a42255c5498115081601440368db70c2203ac076803302aa18ec088849480c72fdc54940618542006a000c00100dd016e0008a9080ab000408e40538002042a026c0011add012e0009342809300048de404380021e8a020c001014100fe0008a4a807b0004591403580022e1a017c001170100b60008b7a805300044fc402780022e22011c0010059006e0008068802f000402a4015800201aa004c4e30a0a2c4a000c675002a002401c8001173e06aa00ac323002a117401c8b9f0cea002400081aa802b005401c80170e16024c9b087110002002433a8023035619bc25c8001001219d49f0801b02de0d4c17384af058204041da93bc8047005c38580930cde12e43888001001219d41cb812b025a4f8400d816f10b20b9c2578363058208341da8040802b12e400087a10cde19d40049361007219440b784af0202083400b842500360b9c00a93e10e16024c388801f058200140f28555277a0c1c9be8029004d005e01c8001001219d400b8d9d0cee117420e401b800211740b792190971005e00b80010cea006c04582712155006e13b8017973e0004004867514260056004867500ce3a92000c015002e0004258805b00c5005e00b833d0035005e00b800109624d84310401b80020054258953501a90056000801709624d840118e8f003619dc017803505c200f402680150aaa548400f8514807b000425886490036002402d80c709b6145c90080a50a2100d633a8d270012399c4a48e8f05ce362caca82c312620c7446986ac805f000433b84b100ca005c9b08e8f004600bc5418fcd05c20052017c001096200ba00dc4a10001005e01e8017000219242589361001219d461b801b1ba255d405a82c0803700043248017186e1c2c01e82e1006a0e543d080090cea096c00d8ce505821cbc70d403d802e00041bf84b1004600f45414035804600042588017006a0e5c1bf8065007b02cc00f89d5152a))) (q (ReplayFast.packedGroup 5 0x5c04780390c1a1994011863f015e3dbc232805f009e576405c8c5c801f006400b8005000201849ac888b1122217c43f87c500222a540078b7f0072119c5b480330466012c9c88b3b268a27f438b93fb03f614aa008c0190002005c002806100162a34119804b26b24edc5688891117200e483c8b61002202e490889f48023023c16b8f6e801700640009359112222e400582330f8a0044025801700723574306863b0c7a01c40118015007218349ac888d10b6222c43f8445003a02ec05f8f6f08ca149433983f5002613bc49f4019802e0014013802d0032119400a8f6f00450066000804104664ae444887c5111621fc9c181fb27f200a2005c5dd0c16198a002c0050016006404280648033002c002802b0151002e000800b0032007c0208023023200e4961860d111a362442d801b015d007e01180050102000400c800b009604c401489ef26b2223401c885b003b183400dc03309290066002800d010227f2005c00b0045003e0258027001a232c56c400b8016001401c800f003a0272007c08100b1002e0028031000201840078119011a02cc0068bf701621c6c02080bd0182070401c8dfb0c1a35748e9888b112e4fcc3ae863b0c7a0f2440e85dd01461a8c81a87e70f6e204c065800b012e026404d81cf06020ec2007c2c30062012c119808100f204342b7888b1122207445c89fd005223dc47d89d517ee27a41f1871b007218346ae80bb0cc61d7431d863d0bba27c435187e70ffe003c14281a9030a04e41d840058002000c0478061000a00941198023002e00bc00c805b004e37ec44788910fae1f1408b811303fe02e40148f13032e06740108151070e366401a803c803300e40018001004a4d6444887c5022602e445c888f0fae258407681ff01d200140118017005e012c52c8233017e006c00f801500a61194249860d13fa0004001808f1e26065c0ce802102a22c9c00c803598ba064a00fc0b9088a023c2488d810cc618e400a85dd00a6128401a88a50f4e20cc2048015011e118c00f80371e3d00be222804b14b208cc047803f1486293c47f935912c2041c44880ed007222e4026860d1aba102c03885dd0baa18ec05c80bf00a611942508493005e00d62318f08805f229461387a70d4652a2012c00100960034011800100c202cc00b8bf701621c6c020808f007237ec306888d1aae22c431f873b015e1a7c051801f88c63dbc22e8f1f0a5a3c9a002c005007200760068061016601040e080012562019c07140058002012c02280388003005c00081c100fa00144fb802501020024a4180468013007c001400580fa001404089f6800b000c00080cf00fa) (q (ReplayFast.packedGroup 2 0x14000804b20c215bc44887c50006002c5238b6b000e27d2005c00b0005001e04081d727f1000e000804b001e4184002856f111a22c494f888b10fe000c0068007013a4cf40d38719014634b40448021011a0e9c071919f00ba0e1c04f400f8002012c002800f0ace224445c888d10b6003403080b30032) (ReplayFast.packedGroup 0 0x2400180010096003c830856f11221f140028a4f16e6001c4fe4005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37734 : (runProg 6 (evenMask 217) (s37734,get4 s37734 0) p37734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h32 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z7128,(R u1 Z3 1)⟩,⟨(R u15 Z737 15),(R Z5019 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1723,Z5984,Z1723,Z1723⟩,⟨(R u113 Z2745 113),(R Z6590 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3735,(R Z7251 u82 82),(R u20 Z158 20)⟩,⟨Z1044,(R (R Z5352 u32 32) u96 96),Z1044,Z1044⟩,⟨(R Z1918 u102 102),Z6098,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2926 49),Z6738,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4146 u32 32) u96 96),(R (R Z7441 u94 94) u116 116),(R u79 Z341 79)⟩,⟨Z1259,(R Z5558 u102 102),Z1259,Z1259⟩,⟨(R Z2214 u44 44),(R Z6227 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),Z6846,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4757 u32 32) u96 96),(R (R Z7693 u46 46) u94 94),(R u15 Z531 15)⟩,⟨(R u20 Z1396 20),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2526 113),(R Z6440 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z6978 u46 46),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7171 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R Z5077 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z6014 u46 46),Z1783,Z1783⟩,⟨Z2783,Z6624,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R Z7281 u82 82),(R u1 Z207 1)⟩,⟨Z1076,(R Z5385 u102 102),Z1076,Z1076⟩,⟨(R u104 Z2004 104),Z6135,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2968,(R (R Z6760 u46 46) u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4379 u32 32) u96 96),(R Z7575 u116 116),(R u104 Z392 104)⟩,⟨Z1290,(R (R (R Z5604 u32 32) u96 96) u112 112),Z1290,Z1290⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6880 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R Z4851 u32 32) u96 96),(R Z7737 u46 46),Z618⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5790 u102 102),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2543 49),Z6472,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z7007,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7198 u46 46) u82 82),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R Z6035 u82 82),Z1815,Z1815⟩,⟨(R u63 Z2815 63),(R Z6695 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3842,Z7324,Z261⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5443 u32 32) u96 96),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6168,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2995,Z6784,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R Z7629 u46 46),(R u65 Z440 65)⟩,⟨Z1306,(R Z5698 u112 112),Z1306,Z1306⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨(R Z3203 u46 46),(R Z6905 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z671,(R Z4888 u106 106),(R (R Z7791 u46 46) u116 116),Z671⟩,⟨(R Z1497 u94 94),(R (R Z5812 u102 102) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2597 49),(R (R Z6519 u46 46) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z7041 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R Z7229 u82 82),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z5175 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1859 108),Z6063,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2881 u24 24),Z6719,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z296 u102 102),Z3880,(R Z7374 u116 116),(R Z296 u102 102)⟩,⟨(R u88 Z1212 88),(R (R Z5510 u32 32) u96 96),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2121,(R Z6199 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6825 u46 46),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z480,(R (R Z4552 u32 32) u96 96),Z7658,Z480⟩,⟨Z1369,(R (R Z5727 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6402,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6929 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,(R (R Z4970 u76 76) u102 102),(R (R Z7850 u46 46) u116 116),Z712⟩,⟨Z1553,(R Z5938 u46 46),Z1553,Z1553⟩,⟨(R u20 Z2665 20),(R Z6554 u46 46),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3458,(R Z7096 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3543,Z7135,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,Z5990,Z1736,Z1736⟩,⟨Z2762,Z6596,Z2762,Z2762⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3756,(R Z7256 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R (R (R Z5366 u32 32) u96 96) u106 106),Z1051,Z1051⟩,⟨Z1923,(R Z6104 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6745 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z4160,(R Z7458 u116 116),Z349⟩,⟨Z1265,(R Z5571 u106 106),Z1265,Z1265⟩,⟨(R u108 Z2223 108),(R Z6232 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,Z6854,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4785,(R Z7706 u94 94),(R u79 Z556 79)⟩,⟨(R u20 Z1403 20),(R (R Z5751 u32 32) u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z6982 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R (R Z7177 u82 82) u94 94),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R (R Z5091 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,(R Z6019 u116 116),Z1789,Z1789⟩,⟨Z2794,(R Z6659 u46 46),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R (R Z7289 u46 46) u82 82),(R u65 Z226 65)⟩,⟨Z1084,(R Z5389 u102 102),Z1084,Z1084⟩,⟨(R u104 Z2010 104),Z6140,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,Z6764,Z2978,Z2978⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4428 u32 32) u96 96),(R (R Z7585 u94 94) u116 116),(R u104 Z397 104)⟩,⟨Z1294,(R Z5619 u102 102),Z1294,Z1294⟩,⟨(R Z2318 u46 46),(R Z6282 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3163 127),(R Z6884 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4855 u32 32) u96 96) u112 112),(R Z7744 u46 46),(R u15 Z630 15)⟩,⟨Z1454,(R (R Z5797 u102 102) u106 106),Z1454,Z1454⟩,⟨(R u49 Z2547 49),Z6486,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7015,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7215 u82 82),(R u65 Z65 65)⟩,⟨Z889,(R (R (R Z5144 u32 32) u96 96) u112 112),Z889,Z889⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨(R u127 Z2840 127),(R Z6702 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z267,Z3849,Z7333,Z267⟩,⟨(R Z1153 u24 24),(R (R (R Z5455 u32 32) u96 96) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2086,(R Z6176 u82 82),Z2086,Z2086⟩,⟨Z3006,Z6791,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4536 u32 32) u96 96),(R (R Z7639 u46 46) u94 94),(R u65 Z449 65)⟩,⟨Z1318,(R (R Z5714 u32 32) u96 96),Z1318,Z1318⟩,⟨Z2384,Z6316,Z2384,Z2384⟩,⟨Z3214,(R Z6909 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z685,(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z7805 u116 116),Z685⟩,⟨Z1507,(R (R Z5819 u106 106) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2633 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,(R Z7045 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R (R Z7235 u82 82) u116 116),(R u65 Z118 65)⟩,⟨(R u20 Z974 20),Z5315,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1874,Z6070,Z1874,Z1874⟩,⟨(R (R Z2885 u24 24) u40 40),Z6723,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3886,(R (R Z7392 u46 46) u116 116),Z300⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R (R Z5533 u32 32) u96 96) u102 102),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R Z2133 u106 106),(R Z6204 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6829 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z485,(R Z4597 u102 102),(R Z7674 u46 46),Z485⟩,⟨Z1376,(R (R Z5731 u32 32) u96 96),Z1376,Z1376⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6411,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3239 63),(R Z6935 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5956,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z6559 u116 116),Z2700,Z2700⟩,⟨Z3467,(R Z7104 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7150,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R (R Z5032 u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5995,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2769,(R Z6615 u46 46),Z2769,Z2769⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3761,(R Z7264 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1058,(R (R Z5370 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1943,Z6112,Z1943,Z1943⟩,⟨(R u113 Z2947 113),(R Z6749 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4272 u32 32) u96 96),Z7467,(R Z375 u40 40)⟩,⟨Z1274,(R (R Z5587 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨(R u108 Z3113 108),(R Z6860 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z568,(R Z4792 u106 106),(R (R Z7719 u46 46) u94 94),Z568⟩,⟨Z1410,(R Z5758 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2534 113),Z6454,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R (R Z6989 u94 94) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7185 u82 82) u116 116),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z5105,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1801,Z6025,Z1801,Z1801⟩,⟨(R Z2802 u102 102),(R Z6664 u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7294,(R u65 Z237 65)⟩,⟨Z1094,(R (R Z5399 u106 106) u112 112),Z1094,Z1094⟩,⟨(R u104 Z2062 104),(R Z6156 u46 46),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2985,Z6771,Z2985,Z2985⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4516 u32 32) u96 96),Z7591,(R u1 Z408 1)⟩,⟨Z1298,(R (R Z5655 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2328,Z6287,Z2328,Z2328⟩,⟨Z3175,Z6893,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R Z4859 u102 102),(R Z7756 u116 116),(R u79 Z647 79)⟩,⟨Z1473,(R Z5802 u102 102),Z1473,Z1473⟩,⟨(R u49 Z2551 49),(R Z6495 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z7031 u46 46) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3665,(R Z7219 u82 82),(R Z87 u82 82)⟩,⟨Z935,(R Z5148 u102 102),Z935,Z935⟩,⟨(R (R Z1844 u40 40) u44 44),Z6051,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z6707 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z272,Z3863,(R (R Z7349 u46 46) u94 94),Z272⟩,⟨(R u88 Z1159 88),(R (R Z5459 u32 32) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,(R Z6187 u82 82),Z2096,Z2096⟩,⟨(R Z3014 u106 106),Z6812,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z459,(R (R (R Z4540 u32 32) u96 96) u112 112),Z7643,Z459⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6334 u46 46),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3224,(R Z6915 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4917 u76 76) u112 112),(R Z7816 u116 116),(R Z695 u46 46)⟩,⟨Z1517,(R (R Z5843 u106 106) u112 112),Z1517,Z1517⟩,⟨(R Z2645 u116 116),(R Z6528 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z7051 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R (R Z7240 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R u20 Z984 20),(R Z5331 u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1885,(R Z6086 u46 46),Z1885,Z1885⟩,⟨(R u104 Z2899 104),Z6729,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4007 u32 32) u96 96),Z7421,(R u15 Z309 15)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5537 u32 32) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2145,(R (R Z6218 u46 46) u82 82),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R (R Z6835 u46 46) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4658 u106 106) u112 112),(R (R Z7682 u46 46) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1383,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1383,Z1383⟩,⟨(R u49 Z2509 49),Z6418,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6943 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5963 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6566,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z7112,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R (R Z7167 u46 46) u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R (R Z5041 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨Z2777,(R Z6619 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z199 1),Z3765,(R Z7270 u82 82),(R u1 Z199 1)⟩,⟨Z1071,(R Z5378 u112 112),Z1071,Z1071⟩,⟨Z1977,(R Z6128 u94 94),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6754 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4296,(R Z7486 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1286,Z1286⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),Z6255,(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112)⟩,⟨(R u63 Z3127 63),Z6872,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4827 u32 32) u96 96),(R (R Z7729 u46 46) u94 94),(R Z588 u44 44)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5775 u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z6460,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z6997 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7191 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5116 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1811,Z6030,Z1811,Z1811⟩,⟨Z2806,Z6670,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3829,(R Z7304 u116 116),Z247⟩,⟨(R u88 Z1105 88),(R Z5414 u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6162,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2989,Z6780,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4520 u32 32) u96 96) u102 102),(R Z7608 u46 46),(R u1 Z420 1)⟩,⟨Z1302,(R (R Z5661 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2339,Z6298,Z2339,Z2339⟩,⟨Z3195,Z6900,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4872 u102 102) u112 112),(R Z7766 u116 116),(R u79 Z658 79)⟩,⟨Z1493,(R (R Z5807 u102 102) u112 112),Z1493,Z1493⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6503 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,Z7036,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R Z7225 u82 82),(R u1 Z92 1)⟩,⟨Z963,(R Z5160 u102 102),Z963,Z963⟩,⟨(R u104 Z1851 104),(R Z6058 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2859,Z6713,Z2859,Z2859⟩⟩,⟨⟨Z284,Z3875,(R Z7359 u116 116),Z284⟩,⟨Z1168,(R (R Z5463 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2105,(R Z6194 u82 82),Z2105,Z2105⟩,⟨Z3018,Z6819,Z3018,Z3018⟩⟩,⟨⟨Z472,(R (R Z4546 u32 32) u96 96),(R Z7649 u116 116),Z472⟩,⟨Z1343,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6343,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u94 94),Z6920,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z704,(R (R Z4943 u76 76) u102 102),(R Z7839 u46 46),Z704⟩,⟨(R Z1521 u32 32),(R Z5870 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u20 Z2656 20),Z6539,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3436,(R Z7064 u46 46),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3716,(R (R Z7246 u82 82) u94 94),(R u20 Z147 20)⟩,⟨(R (R u20 Z991 20) u24 24),Z5339,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1896,(R Z6091 u116 116),Z1896,Z1896⟩,⟨Z2912,Z6733,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7431 u116 116),(R u79 Z331 79)⟩,⟨Z1248,(R (R Z5541 u32 32) u96 96),Z1248,Z1248⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6223 u82 82) u116 116),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3073,Z6840,Z3073,Z3073⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4737 u76 76),(R Z7686 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1390,(R (R (R Z5743 u32 32) u96 96) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z6434 u46 46),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6971 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5970,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6579,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z7122 u94 94),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7129,(R u1 Z4 1)⟩,⟨(R u15 Z738 15),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1730,(R Z5985 u94 94),Z1730,Z1730⟩,⟨Z2750,(R Z6591 u116 116),Z2750,Z2750⟩⟩,⟨⟨Z159,Z3737,(R (R Z7253 u46 46) u82 82),Z159⟩,⟨Z1045,(R (R Z5363 u32 32) u96 96),Z1045,Z1045⟩,⟨(R Z1919 u102 102),Z6100,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2927 49),Z6739,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4147 u32 32) u96 96),(R Z7442 u94 94),(R u79 Z343 79)⟩,⟨Z1260,Z5561,Z1260,Z1260⟩,⟨(R u108 Z2217 108),(R Z6228 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z6847,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4758,(R (R Z7694 u94 94) u116 116),(R u79 Z550 79)⟩,⟨Z1397,(R (R (R Z5748 u32 32) u96 96) u112 112),Z1397,Z1397⟩,⟨(R u113 Z2527 113),Z6442,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6979 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7173 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z5078,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1786,(R Z6015 u46 46),Z1786,Z1786⟩,⟨Z2788,Z6626,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R Z7282 u82 82),(R u1 Z213 1)⟩,⟨Z1081,(R (R Z5386 u102 102) u112 112),Z1081,Z1081⟩,⟨(R u104 Z2006 104),Z6136,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2971,(R (R Z6761 u82 82) u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4380 u32 32) u96 96),Z7577,(R u88 Z393 88)⟩,⟨Z1291,(R (R Z5605 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2312,Z6270,Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z6881 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4852 u32 32) u96 96) u106 106),(R Z7738 u116 116),(R u15 Z620 15)⟩,⟨Z1447,(R Z5791 u102 102),Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R Z6482 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7012 u46 46),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R (R Z7199 u82 82) u116 116),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5140 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z6036 u82 82),Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R Z6696 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3845,(R Z7329 u116 116),Z262⟩,⟨Z1129,(R Z5447 u106 106),Z1129,Z1129⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6170 u82 82),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2998,Z6785,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4530 u32 32) u96 96),(R Z7631 u116 116),(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1307,Z1307⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨Z3208,(R (R Z6906 u82 82) u94 94),Z3208,Z3208⟩⟩,⟨⟨Z676,(R Z4890 u112 112),(R Z7792 u46 46),Z676⟩,⟨Z1499,(R (R Z5813 u102 102) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R (R Z6520 u46 46) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R (R Z7042 u82 82) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z7230 u82 82),(R u65 Z115 65)⟩,⟨Z969,(R Z5179 u112 112),Z969,Z969⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6064,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6720 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z297 u102 102),Z3881,Z7375,(R Z297 u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z5521 u32 32) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2122,(R Z6200 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6826 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z482,(R Z4553 u102 102),(R Z7663 u46 46),Z482⟩,⟨Z1370,(R (R (R Z5728 u32 32) u96 96) u112 112),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6404,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6930,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R (R Z4975 u76 76) u112 112),(R Z7852 u116 116),Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5942 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2666 20),(R Z6555 u46 46),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3460,Z7097,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7142 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R (R Z5028 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1737,Z5991,Z1737,Z1737⟩,⟨Z2764,Z6600,Z2764,Z2764⟩⟩,⟨⟨(R Z189 u76 76),Z3758,(R (R Z7261 u46 46) u82 82),(R Z189 u76 76)⟩,⟨Z1052,(R (R Z5367 u32 32) u96 96),Z1052,Z1052⟩,⟨Z1930,Z6106,Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z6746,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z4172,Z7459,Z353⟩,⟨Z1267,(R Z5581 u112 112),Z1267,Z1267⟩,⟨(R u108 Z2224 108),Z6234,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),Z6855,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4788 u32 32) u96 96),(R (R Z7708 u46 46) u94 94),(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5752 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z6984 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R Z7178 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z5094,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z6022,Z1791,Z1791⟩,⟨Z2797,(R Z6660 u46 46),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),Z3814,(R (R Z7290 u82 82) u116 116),(R u65 Z227 65)⟩,⟨Z1085,(R Z5390 u106 106),Z1085,Z1085⟩,⟨(R u104 Z2013 104),Z6147,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2979,Z6767,Z2979,Z2979⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4470 u32 32) u96 96),(R Z7587 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1295,(R (R Z5621 u102 102) u112 112),Z1295,Z1295⟩,⟨(R Z2319 u46 46),(R Z6283 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3164 127),Z6885,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4856 u32 32) u96 96),(R Z7745 u116 116),(R u15 Z634 15)⟩,⟨Z1455,(R (R (R Z5798 u102 102) u106 106) u112 112),Z1455,Z1455⟩,⟨(R u49 Z2548 49),Z6488,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z7023 u46 46),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R (R Z7216 u82 82) u94 94),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5145 u32 32) u96 96),Z917,Z917⟩,⟨Z1828,Z6042,Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R Z6703 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z268,Z3854,(R Z7340 u116 116),Z268⟩,⟨(R Z1154 u24 24),(R (R Z5456 u32 32) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,(R Z6182 u82 82),Z2089,Z2089⟩,⟨Z3009,(R Z6807 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4537 u32 32) u96 96) u112 112),(R (R Z7640 u94 94) u116 116),(R u65 Z450 65)⟩,⟨Z1324,(R (R Z5715 u32 32) u96 96),Z1324,Z1324⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6318,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3215,(R Z6911 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z688,(R (R Z4912 u76 76) u102 102),(R (R Z7812 u46 46) u116 116),Z688⟩,⟨Z1508,(R Z5824 u112 112),Z1508,Z1508⟩,⟨(R u113 Z2634 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z7047 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7236 u82 82),(R u65 Z126 65)⟩,⟨(R u20 Z978 20),(R (R Z5316 u32 32) u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1875,Z6071,Z1875,Z1875⟩,⟨(R u104 Z2888 104),Z6725,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3980,(R Z7395 u116 116),(R u15 Z302 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5534 u32 32) u96 96),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6210 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6830 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z491,(R Z4601 u102 102),(R Z7675 u116 116),Z491⟩,⟨Z1377,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1377,Z1377⟩,⟨(R (R Z2477 u44 44) u46 46),Z6412,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3241 63),Z6936,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5002 u32 32) u76 76) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5959,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6560 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7106,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R Z7159 u46 46),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R Z5035 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1761 u102 102),Z5996,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2773,(R Z6616 u46 46),Z2773,Z2773⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3762,(R Z7266 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨Z1064,(R (R Z5371 u32 32) u96 96),Z1064,Z1064⟩,⟨(R (R Z1945 u40 40) u46 46),Z6118,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2952 113),(R Z6751 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4278 u102 102),(R Z7476 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R Z5589 u102 102),Z1282,Z1282⟩,⟨(R u108 Z2276 108),Z6248,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3116 108),Z6861,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z579,(R Z4795 u112 112),(R (R Z7720 u94 94) u116 116),Z579⟩,⟨(R u20 Z1414 20),(R Z5759 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2535 113),Z6455,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z6990 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7186 u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z5111 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z6026,Z1808,Z1808⟩,⟨(R Z2803 u102 102),Z6666,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R Z7296 u94 94),(R u65 Z238 65)⟩,⟨Z1095,(R Z5404 u112 112),Z1095,Z1095⟩,⟨(R u104 Z2063 104),(R Z6158 u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2986,(R Z6775 u46 46),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4517 u32 32) u96 96) u102 102),(R Z7593 u46 46),(R u1 Z411 1)⟩,⟨Z1299,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1299,Z1299⟩,⟨Z2329,Z6288,Z2329,Z2329⟩,⟨Z3177,Z6895,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R Z4864 u112 112),(R (R Z7763 u46 46) u116 116),(R u79 Z648 79)⟩,⟨Z1490,(R (R Z5803 u102 102) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2572 113),(R Z6496 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z7032 u46 46),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z7221 u82 82),Z88⟩,⟨Z960,(R Z5153 u112 112),Z960,Z960⟩,⟨(R u104 Z1845 104),Z6054,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2850 127),(R Z6708 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z273,Z3866,(R (R Z7350 u94 94) u116 116),Z273⟩,⟨(R u88 Z1161 88),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2099,(R Z6188 u82 82),Z2099,Z2099⟩,⟨(R Z3015 u106 106),(R Z6814 u46 46),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z463,(R (R Z4542 u32 32) u96 96),Z7644,Z463⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5719 u32 32) u96 96) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6336 u46 46),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3225 u94 94),(R Z6916 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4938 u76 76),Z7817,(R Z696 u46 46)⟩,⟨Z1518,(R (R Z5847 u106 106) u112 112),Z1518,Z1518⟩,⟨Z2653,(R Z6532 u94 94),Z2653,Z2653⟩,⟨Z3432,(R Z7052 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,(R (R Z7242 u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R u20 Z985 20),Z5332,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1892,(R Z6087 u46 46),Z1892,Z1892⟩,⟨(R u88 Z2900 88),Z6730,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4008 u32 32) u96 96),(R Z7423 u94 94),(R u15 Z314 15)⟩,⟨Z1235,(R (R (R Z5538 u32 32) u96 96) u112 112),Z1235,Z1235⟩,⟨Z2146,(R (R Z6219 u46 46) u82 82),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4678 u112 112),(R Z7683 u46 46),(R (R Z508 u76 76) u106 106)⟩,⟨Z1387,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1387,Z1387⟩,⟨(R u49 Z2510 49),Z6419,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z6944,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6568,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z7114 u46 46),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7168 u46 46),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z5042 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨Z2778,(R Z6620 u116 116),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R Z7271 u82 82),(R u1 Z200 1)⟩,⟨Z1072,(R Z5382 u102 102),Z1072,Z1072⟩,⟨Z1989,Z6130,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z6755 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4326 u32 32) u96 96),(R Z7487 u116 116),(R u88 Z382 88)⟩,⟨Z1287,(R (R Z5600 u32 32) u96 96),Z1287,Z1287⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z6256,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R u63 Z3128 63),Z6873,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4838 u32 32) u96 96),(R (R Z7730 u94 94) u116 116),(R Z589 u44 44)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5779 u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2540 113),Z6462,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z6998 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7192 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5120 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,Z6031,Z1812,Z1812⟩,⟨(R u63 Z2808 63),Z6672,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z251,Z3830,Z7305,Z251⟩,⟨(R u88 Z1106 88),Z5419,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6163,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2990,Z6781,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4522 u32 32) u96 96),(R Z7609 u116 116),(R u1 Z426 1)⟩,⟨Z1303,(R (R Z5662 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2340,Z6300,Z2340,Z2340⟩,⟨(R Z3198 u46 46),(R Z6901 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4873 u102 102),(R Z7767 u116 116),(R u79 Z659 79)⟩,⟨(R Z1494 u94 94),(R Z5808 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,(R Z6504 u94 94),Z2594,Z2594⟩,⟨Z3378,(R Z7037 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7226 u82 82),(R u1 Z100 1)⟩,⟨(R Z964 u84 84),(R (R Z5161 u102 102) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1853 108),(R Z6059 u94 94),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2860,(R Z6714 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z287,Z3876,Z7360,Z287⟩,⟨Z1174,(R (R Z5477 u102 102) u112 112),Z1174,Z1174⟩,⟨Z2107,(R Z6195 u82 82),Z2107,Z2107⟩,⟨(R u63 Z3019 63),Z6820,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z474,(R (R Z4547 u32 32) u96 96),Z7650,Z474⟩,⟨Z1362,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6344,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u94 94),(R Z6921 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z706,(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z7840 u116 116),Z706⟩,⟨(R Z1522 u32 32),Z5872,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u20 Z2657 20),Z6540,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3437,Z7066,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3718,(R (R Z7247 u82 82) u94 94),(R u20 Z149 20)⟩,⟨(R (R u20 Z996 20) u24 24),Z5340,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1897,(R Z6092 u116 116),Z1897,Z1897⟩,⟨(R u49 Z2917 49),Z6735,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4079 u32 32) u76 76) u96 96),Z7432,(R u79 Z334 79)⟩,⟨Z1251,(R (R Z5552 u102 102) u106 106),Z1251,Z1251⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6224 u82 82) u116 116),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3086,Z6842,Z3086,Z3086⟩⟩,⟨⟨Z512,(R (R (R Z4740 u32 32) u76 76) u96 96),Z7687,Z512⟩,⟨Z1392,(R (R Z5744 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u49 Z2518 49),(R Z6435 u46 46),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z6972,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5978,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R (R Z7125 u94 94) u116 116),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R Z7133 u46 46),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R (R Z5023 u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1734,(R Z5986 u94 94),Z1734,Z1734⟩,⟨Z2753,Z6594,Z2753,Z2753⟩⟩,⟨⟨(R u20 Z160 20),Z3739,(R (R Z7254 u82 82) u116 116),(R u20 Z160 20)⟩,⟨Z1046,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1046,Z1046⟩,⟨(R Z1920 u102 102),(R Z6102 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2929 49),Z6742,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4148 u32 32) u96 96),Z7444,(R u79 Z344 79)⟩,⟨Z1262,(R (R Z5568 u106 106) u112 112),Z1262,Z1262⟩,⟨(R u108 Z2218 108),(R Z6230 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),(R Z6852 u46 46),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4761 u106 106),(R Z7695 u94 94),(R u79 Z551 79)⟩,⟨Z1398,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2528 113),Z6443,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z6980,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,(R Z7175 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R Z5084 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,(R Z6016 u46 46),Z1787,Z1787⟩,⟨Z2790,Z6628,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R (R (R Z7287 u46 46) u82 82) u116 116),(R u65 Z221 65)⟩,⟨Z1082,(R Z5387 u102 102),Z1082,Z1082⟩,⟨(R u104 Z2007 104),Z6138,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2975,(R Z6762 u82 82),Z2975,Z2975⟩⟩,⟨⟨(R u104 Z394 104),Z4419,(R Z7578 u94 94),(R u104 Z394 104)⟩,⟨Z1292,(R (R Z5606 u32 32) u96 96),Z1292,Z1292⟩,⟨(R Z2316 u46 46),Z6272,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3154 127),(R Z6882 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4853 u32 32) u96 96),Z7739,(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5792 u102 102) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R Z6483 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z7013 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7200 u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨(R u127 Z2834 127),(R Z6698 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z263,Z3847,Z7330,Z263⟩,⟨(R Z1150 u24 24),Z5452,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R Z6172 u82 82),Z2083,Z2083⟩,⟨Z3002,(R Z6789 u46 46),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4532 u32 32) u96 96),(R Z7633 u94 94),(R u65 Z446 65)⟩,⟨Z1308,(R (R (R Z5710 u32 32) u96 96) u106 106),Z1308,Z1308⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨Z3209,(R Z6907 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z679,(R Z4894 u112 112),(R Z7794 u116 116),Z679⟩,⟨Z1505,(R Z5814 u102 102),Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R (R Z6521 u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7043 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7232 u82 82),(R u65 Z116 65)⟩,⟨(R u20 Z972 20),(R Z5183 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1871,Z6067,Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),Z6721,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z7385 u116 116),(R Z298 u102 102)⟩,⟨(R u88 Z1224 88),(R Z5525 u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2130 u106 106),(R Z6202 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),Z6827,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,(R Z4561 u106 106),(R Z7664 u116 116),Z483⟩,⟨Z1371,(R (R Z5729 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6408 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z6931,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4979 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5943 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2667 20),(R Z6556 u46 46),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3463,Z7098,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,Z7144,(R u1 Z15 1)⟩,⟨(R u79 Z744 79),(R (R Z5029 u76 76) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1754,Z5992,Z1754,Z1754⟩,⟨Z2767,Z6607,Z2767,Z2767⟩⟩,⟨⟨(R Z190 u84 84),Z3759,(R (R Z7262 u82 82) u116 116),(R Z190 u84 84)⟩,⟨Z1053,(R (R Z5368 u32 32) u96 96),Z1053,Z1053⟩,⟨Z1931,Z6108,Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z4267,(R Z7464 u46 46),Z354⟩,⟨Z1268,(R Z5583 u112 112),Z1268,Z1268⟩,⟨(R u108 Z2225 108),Z6242,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3109 108),Z6857,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z562 u76 76),Z4789,(R (R Z7709 u94 94) u116 116),(R Z562 u76 76)⟩,⟨(R u20 Z1408 20),(R (R Z5754 u102 102) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2532 113),(R Z6450 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z6986 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3604,(R Z7180 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),(R Z5095 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z6023,Z1796,Z1796⟩,⟨(R Z2800 u102 102),(R Z6662 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R (R Z7291 u82 82) u116 116),(R u65 Z232 65)⟩,⟨Z1086,(R Z5393 u112 112),Z1086,Z1086⟩,⟨Z2016,Z6148,Z2016,Z2016⟩,⟨Z2981,(R Z6768 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4472 u32 32) u96 96),Z7588,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1296,(R (R Z5653 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2326,(R Z6284 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6890 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4857 u32 32) u96 96),Z7747,(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5800 u102 102) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6490,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R Z7024 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7217 u82 82),(R u65 Z68 65)⟩,⟨(R u20 Z922 20),(R (R Z5146 u32 32) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1834,Z6043,Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R Z6704 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z270,Z3860,Z7341,Z270⟩,⟨(R u88 Z1156 88),(R (R (R Z5457 u32 32) u96 96) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,(R Z6184 u82 82),Z2090,Z2090⟩,⟨(R Z3012 u106 106),Z6808,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4538 u32 32) u96 96) u112 112),(R Z7641 u94 94),(R u65 Z452 65)⟩,⟨Z1330,(R (R Z5716 u32 32) u96 96),Z1330,Z1330⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6319,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3217,(R (R Z6913 u46 46) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z693 u46 46),(R Z4913 u76 76),(R Z7813 u46 46),(R Z693 u46 46)⟩,⟨Z1509,(R Z5828 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2635 113),(R Z6526 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R (R Z7049 u46 46) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7237 u82 82),(R u65 Z127 65)⟩,⟨(R u20 Z979 20),Z5328,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1879,Z6079,Z1879,Z1879⟩,⟨(R u88 Z2889 88),(R Z6727 u46 46),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4005 u32 32) u96 96),(R Z7396 u116 116),(R u15 Z305 15)⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R (R Z5535 u32 32) u96 96) u106 106),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2135,(R Z6211 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6831 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R (R Z4606 u102 102) u112 112),Z7676,Z502⟩,⟨Z1381,(R (R (R (R Z5734 u32 32) u96 96) u106 106) u112 112),Z1381,Z1381⟩,⟨(R (R Z2478 u40 40) u46 46),Z6414,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3244 63),Z6937,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5960,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7107 u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7160 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z5037 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),Z5998,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2775,(R Z6617 u116 116),Z2775,Z2775⟩⟩,⟨⟨Z194,Z3763,(R (R Z7268 u46 46) u82 82),Z194⟩,⟨Z1065,(R (R Z5372 u32 32) u96 96),Z1065,Z1065⟩,⟨(R (R Z1948 u40 40) u46 46),Z6120,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u113 Z2953 113),(R Z6752 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4284,(R (R Z7483 u46 46) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,(R Z5591 u106 106),Z1283,Z1283⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z6250 u94 94),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R Z3119 u116 116),Z6862,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z586,(R (R Z4815 u32 32) u96 96),(R (R (R Z7727 u46 46) u94 94) u116 116),Z586⟩,⟨Z1424,(R (R Z5770 u106 106) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2536 113),Z6456,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6992,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7187 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z5112,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z6027,Z1809,Z1809⟩,⟨(R Z2804 u102 102),Z6667,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7297,(R u65 Z239 65)⟩,⟨Z1096,(R Z5408 u112 112),Z1096,Z1096⟩,⟨(R u104 Z2066 104),(R Z6159 u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2987,(R Z6776 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4518 u32 32) u96 96) u102 102),(R Z7594 u116 116),(R u1 Z414 1)⟩,⟨Z1300,(R (R (R Z5659 u32 32) u96 96) u112 112),Z1300,Z1300⟩,⟨Z2330,Z6290,Z2330,Z2330⟩,⟨Z3182,(R Z6898 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4869 u102 102) u106 106),(R Z7764 u46 46),(R u79 Z656 79)⟩,⟨Z1491,(R Z5804 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2573 113),(R Z6499 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R Z7034 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R (R Z7223 u46 46) u82 82),(R u1 Z90 1)⟩,⟨Z961,(R (R Z5158 u102 102) u106 106),Z961,Z961⟩,⟨(R u108 Z1846 108),Z6055,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2852 127),Z6710,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3873,(R Z7351 u94 94),Z275⟩,⟨(R u88 Z1162 88),(R (R Z5461 u32 32) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,(R (R Z6190 u82 82) u94 94),Z2102,Z2102⟩,⟨(R Z3016 u106 106),Z6817,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z466,(R (R Z4544 u32 32) u96 96),Z7646,Z466⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5720 u32 32) u96 96) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6338 u116 116),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R Z3226 u94 94),Z6917,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z697 u46 46),(R (R (R Z4941 u32 32) u76 76) u96 96),(R (R Z7837 u46 46) u116 116),(R Z697 u46 46)⟩,⟨Z1519,(R (R Z5849 u106 106) u112 112),Z1519,Z1519⟩,⟨(R u20 Z2654 20),Z6536,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3433,Z7058,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R (R (R Z7244 u46 46) u82 82) u94 94),Z139⟩,⟨(R u20 Z986 20),Z5335,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1893,(R Z6088 u46 46),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6731 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),Z7424,(R u15 Z320 15)⟩,⟨Z1239,(R (R Z5539 u32 32) u96 96),Z1239,Z1239⟩,⟨Z2156,(R (R Z6220 u46 46) u82 82),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6837 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4733 u76 76),(R Z7684 u46 46),(R (R Z509 u76 76) u106 106)⟩,⟨Z1388,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6420,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6959,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6571,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,(R Z7115 u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7169 u46 46),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R Z5050 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1773,Z6007,Z1773,Z1773⟩,⟨Z2779,Z6622,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R (R Z7279 u46 46) u82 82),(R u1 Z201 1)⟩,⟨Z1074,(R (R Z5383 u102 102) u106 106),Z1074,Z1074⟩,⟨(R Z2001 u40 40),Z6131,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,(R Z6756 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4328 u32 32) u96 96),(R Z7567 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1288,Z1288⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6260,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨(R u63 Z3140 63),(R (R Z6878 u46 46) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4849 u32 32) u96 96),(R (R Z7731 u94 94) u116 116),(R Z590 u44 44)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5785 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2541,Z6464,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z7000,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7193 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5127 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,Z6032,Z1813,Z1813⟩,⟨(R u63 Z2811 63),(R (R Z6691 u46 46) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z256,Z3831,Z7306,Z256⟩,⟨Z1112,(R (R Z5420 u32 32) u96 96),Z1112,Z1112⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6164,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2991,(R Z6782 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4524 u32 32) u96 96),(R Z7620 u116 116),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z5676 u102 102) u112 112),Z1304,Z1304⟩,⟨Z2341,Z6302,Z2341,Z2341⟩,⟨(R Z3200 u46 46),(R Z6902 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4879 u112 112),Z7768,(R u79 Z660 79)⟩,⟨(R Z1495 u94 94),(R Z5810 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2595 49),(R Z6511 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z7038 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R (R Z7227 u82 82) u94 94),(R u1 Z101 1)⟩,⟨(R Z965 u84 84),(R Z5168 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6060 u94 94),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2870,Z6715,Z2870,Z2870⟩⟩,⟨⟨Z290,Z3878,Z7361,Z290⟩,⟨Z1181,(R Z5478 u102 102),Z1181,Z1181⟩,⟨Z2108,(R Z6196 u82 82),Z2108,Z2108⟩,⟨(R u63 Z3023 63),Z6821,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z475,(R (R Z4548 u32 32) u96 96),Z7651,Z475⟩,⟨Z1364,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6346,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z6922,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R (R (R Z4968 u32 32) u76 76) u96 96),(R Z7841 u116 116),Z708⟩,⟨Z1525,Z5882,Z1525,Z1525⟩,⟨(R u20 Z2660 20),Z6547,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3452,Z7067,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z150,Z3719,(R Z7248 u82 82),Z150⟩,⟨Z1023,(R (R Z5341 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1911,Z6094,Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6736,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4080 u32 32) u76 76) u96 96),Z7433,(R u79 Z335 79)⟩,⟨Z1254,(R Z5554 u102 102),Z1254,Z1254⟩,⟨Z2189,(R Z6225 u82 82),Z2189,Z2189⟩,⟨(R Z3092 u44 44),(R Z6844 u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4742 u76 76) u102 102),(R Z7688 u94 94),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5745 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z6436 u46 46),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z6974,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6587 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7126 u94 94),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3542,(R Z7134 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R (R Z5024 u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1735,(R Z5988 u94 94),Z1735,Z1735⟩,⟨Z2761,Z6595,Z2761,Z2761⟩⟩,⟨⟨(R u20 Z161 20),Z3741,(R Z7255 u82 82),(R u20 Z161 20)⟩,⟨Z1048,(R (R Z5365 u32 32) u96 96),Z1048,Z1048⟩,⟨(R Z1922 u102 102),(R Z6103 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6744 u46 46),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4156 u102 102),(R Z7450 u116 116),(R u79 Z346 79)⟩,⟨Z1264,(R Z5569 u106 106),Z1264,Z1264⟩,⟨(R u108 Z2219 108),(R Z6231 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),(R Z6853 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4764 u112 112),(R (R Z7702 u94 94) u116 116),(R u79 Z555 79)⟩,⟨(R u20 Z1402 20),(R (R Z5750 u32 32) u96 96),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2529 113),Z6444,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z6981,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R Z7176 u82 82),(R u65 Z30 65)⟩,⟨Z758,Z5090,Z758,Z758⟩,⟨Z1788,(R Z6018 u116 116),Z1788,Z1788⟩,⟨Z2792,(R Z6658 u46 46),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R (R Z7288 u46 46) u82 82),(R u65 Z225 65)⟩,⟨Z1083,(R Z5388 u102 102),Z1083,Z1083⟩,⟨(R u104 Z2009 104),Z6139,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,(R Z6763 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4426 u32 32) u96 96),(R (R Z7584 u46 46) u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1293,(R (R Z5607 u32 32) u96 96),Z1293,Z1293⟩,⟨(R Z2317 u46 46),(R Z6280 u46 46),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3162 127),Z6883,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4854 u32 32) u96 96),Z7740,(R u15 Z622 15)⟩,⟨Z1453,(R (R Z5796 u102 102) u106 106),Z1453,Z1453⟩,⟨(R u49 Z2546 49),(R Z6484 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7201 u82 82),(R u65 Z63 65)⟩,⟨(R u20 Z875 20),(R (R Z5143 u32 32) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1821,Z6039,Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R Z6700 u46 46),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z266,Z3848,Z7331,Z266⟩,⟨(R Z1151 u24 24),(R (R Z5454 u32 32) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2084,(R Z6174 u82 82),Z2084,Z2084⟩,⟨Z3004,(R Z6790 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4534 u32 32) u96 96),(R Z7637 u94 94),(R u65 Z447 65)⟩,⟨Z1317,(R (R (R Z5713 u32 32) u96 96) u112 112),Z1317,Z1317⟩,⟨Z2347,Z6314,Z2347,Z2347⟩,⟨Z3211,(R Z6908 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z682,(R Z4900 u112 112),(R Z7795 u116 116),Z682⟩,⟨Z1506,(R Z5816 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2632 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R Z7044 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R (R Z7234 u46 46) u82 82),(R u65 Z117 65)⟩,⟨(R u20 Z973 20),Z5313,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1873,Z6068,Z1873,Z1873⟩,⟨(R (R Z2884 u24 24) u40 40),Z6722,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z299 u102 102),Z3885,Z7387,(R Z299 u102 102)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z5532 u32 32) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2131 u106 106),(R Z6203 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),Z6828,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,(R (R Z4593 u102 102) u106 106),Z7665,Z484⟩,⟨Z1375,(R (R Z5730 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6410,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3238 63),Z6934,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R (R Z4980 u32 32) u76 76) u96 96),Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5955,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,(R Z6558 u116 116),Z2668,Z2668⟩,⟨Z3465,Z7099,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7149 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R Z5030 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5994,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2768,Z6608,Z2768,Z2768⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3760,(R Z7263 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨Z1057,(R (R (R Z5369 u32 32) u96 96) u112 112),Z1057,Z1057⟩,⟨Z1934,Z6110,Z1934,Z1934⟩,⟨(R u113 Z2946 113),(R Z6748 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,(R (R Z4270 u32 32) u96 96),Z7466,Z364⟩,⟨Z1273,Z5585,Z1273,Z1273⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨Z3110,(R Z6859 u46 46),Z3110,Z3110⟩⟩,⟨⟨Z567,(R Z4790 u102 102),(R Z7710 u94 94),Z567⟩,⟨(R u20 Z1409 20),(R (R Z5757 u102 102) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2533 113),(R Z6452 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R (R Z6988 u46 46) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7184 u46 46) u82 82),Z35⟩,⟨(R u15 Z763 15),(R (R Z5104 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,Z6024,Z1797,Z1797⟩,⟨Z2801,(R Z6663 u116 116),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7292 u82 82),(R u65 Z233 65)⟩,⟨Z1093,(R Z5398 u106 106),Z1093,Z1093⟩,⟨Z2029,(R Z6155 u46 46),Z2029,Z2029⟩,⟨Z2984,Z6769,Z2984,Z2984⟩⟩,⟨⟨Z406,(R (R Z4514 u32 32) u96 96),Z7589,Z406⟩,⟨Z1297,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1297,Z1297⟩,⟨Z2327,Z6286,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6891,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4858 u32 32) u96 96),(R Z7755 u46 46),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5801 u102 102) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z6492,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7218 u82 82),(R u65 Z70 65)⟩,⟨Z934,(R (R Z5147 u32 32) u96 96),Z934,Z934⟩,⟨(R (R Z1843 u40 40) u44 44),Z6050,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R Z6706 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z271,Z3861,(R Z7343 u94 94),Z271⟩,⟨(R u88 Z1158 88),(R (R Z5458 u32 32) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,(R Z6186 u82 82),Z2095,Z2095⟩,⟨Z3013,Z6810,Z3013,Z3013⟩⟩,⟨⟨Z455,(R (R (R Z4539 u32 32) u96 96) u112 112),(R Z7642 u94 94),Z455⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5717 u32 32) u96 96) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6326,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3220,(R (R Z6914 u82 82) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R Z694 u46 46),(R Z4916 u76 76),(R Z7815 u116 116),(R Z694 u46 46)⟩,⟨Z1510,(R (R Z5839 u106 106) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R Z6527 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7050 u82 82) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R (R Z7239 u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R u20 Z980 20),(R (R Z5329 u32 32) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1880,Z6080,Z1880,Z1880⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6728 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4006 u32 32) u96 96),Z7413,(R u15 Z308 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5536 u32 32) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2144,(R Z6212 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6833 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4633 u112 112),Z7677,(R Z506 u76 76)⟩,⟨Z1382,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),Z6416,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R Z6942 u46 46),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5004 u32 32) u76 76) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z7108,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7161,(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5999,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2776,(R Z6618 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R (R Z7269 u82 82) u116 116),(R u1 Z195 1)⟩,⟨Z1070,(R Z5373 u102 102),Z1070,Z1070⟩,⟨(R (R Z1950 u40 40) u46 46),Z6124,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u113 Z2955 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4292,(R Z7484 u46 46),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R (R Z5598 u32 32) u96 96),Z1285,Z1285⟩,⟨(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112),(R Z6252 u94 94),(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112)⟩,⟨Z3124,(R Z6870 u46 46),Z3124,Z3124⟩⟩,⟨⟨(R Z587 u44 44),Z4816,(R (R Z7728 u46 46) u94 94),(R Z587 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5774,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z6459,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z6995,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7190 u82 82),(R u1 Z39 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5115,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1810,Z6028,Z1810,Z1810⟩,⟨(R Z2805 u102 102),Z6668,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z244,Z3828,Z7301,Z244⟩,⟨(R Z1100 u24 24),(R Z5412 u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2075 104),(R Z6160 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2988,Z6777,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4519 u32 32) u96 96) u102 102),Z7604,(R u1 Z415 1)⟩,⟨Z1301,(R (R Z5660 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2338,Z6292,Z2338,Z2338⟩,⟨Z3192,Z6899,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z657 79),(R Z4870 u102 102),(R Z7765 u46 46),(R u79 Z657 79)⟩,⟨Z1492,(R Z5806 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2575 113),(R Z6500 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7035 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R (R Z7224 u82 82) u116 116),(R u1 Z91 1)⟩,⟨Z962,(R Z5159 u102 102),Z962,Z962⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6056,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2855,Z6712,Z2855,Z2855⟩⟩,⟨⟨Z281,Z3874,Z7356,Z281⟩,⟨(R u88 Z1165 88),(R (R Z5462 u32 32) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2104,(R (R Z6192 u82 82) u94 94),Z2104,Z2104⟩,⟨(R Z3017 u106 106),(R Z6818 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z471,(R (R Z4545 u32 32) u96 96),(R Z7648 u46 46),Z471⟩,⟨Z1341,(R (R (R (R Z5721 u32 32) u96 96) u102 102) u112 112),Z1341,Z1341⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,⟨(R Z3227 u94 94),Z6919,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z702,(R Z4942 u76 76),(R Z7838 u46 46),Z702⟩,⟨Z1520,(R Z5853 u112 112),Z1520,Z1520⟩,⟨Z2655,Z6538,Z2655,Z2655⟩,⟨Z3434,Z7062,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R (R (R Z7245 u82 82) u94 94) u116 116),Z141⟩,⟨(R u20 Z990 20),Z5337,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1894,(R Z6090 u116 116),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6732,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4077 u32 32) u76 76) u96 96),Z7428,(R u79 Z328 79)⟩,⟨Z1242,(R (R Z5540 u32 32) u96 96),Z1242,Z1242⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6222 u82 82) u116 116),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3071,(R Z6838 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u106 106),(R Z4735 u76 76),(R Z7685 u116 116),(R Z510 u106 106)⟩,⟨Z1389,(R (R Z5740 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6426,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z6969,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5968,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6572,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,Z7117,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7170 u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R (R Z5053 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1774,Z6008,Z1774,Z1774⟩,⟨Z2781,Z6623,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R (R Z7280 u82 82) u116 116),(R u1 Z206 1)⟩,⟨Z1075,(R Z5384 u102 102),Z1075,Z1075⟩,⟨(R Z2002 u40 40),Z6132,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R Z6758 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4377 u32 32) u96 96),Z7568,(R u88 Z391 88)⟩,⟨Z1289,(R (R Z5602 u32 32) u96 96),Z1289,Z1289⟩,⟨(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112),Z6262,(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6879 u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4850 u32 32) u96 96) u102 102),(R Z7732 u94 94),(R Z591 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5789 u102 102) u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2542 49),Z6470,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7006 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7196 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5138 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z6034 u82 82),Z1814,Z1814⟩,⟨(R u63 Z2814 63),(R (R Z6692 u46 46) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z260,Z3832,Z7322,Z260⟩,⟨(R u88 Z1118 88),(R (R Z5432 u32 32) u96 96),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6166,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2992,Z6783,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4525 u32 32) u96 96) u106 106),(R (R Z7627 u46 46) u116 116),(R u65 Z437 65)⟩,⟨Z1305,(R Z5683 u112 112),Z1305,Z1305⟩,⟨Z2342,(R Z6308 u94 94),Z2342,Z2342⟩,⟨(R Z3201 u46 46),(R Z6904 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z669,(R (R Z4885 u106 106) u112 112),(R Z7773 u116 116),Z669⟩,⟨(R Z1496 u94 94),(R (R Z5811 u102 102) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2596 49),(R Z6512 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7040 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R Z7228 u82 82),(R u1 Z103 1)⟩,⟨(R Z966 u84 84),(R (R Z5174 u106 106) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1857 104),Z6062,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2880 u40 40),Z6716,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3879,Z7371,(R Z295 u102 102)⟩,⟨(R u88 Z1211 88),Z5509,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2109,(R Z6198 u82 82),Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6823,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z478,(R (R Z4550 u32 32) u96 96),(R Z7657 u116 116),Z478⟩,⟨Z1366,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6348,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z6924,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R Z4969 u76 76),(R (R Z7849 u46 46) u116 116),Z710⟩,⟨(R Z1526 u32 32),Z5891,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2664,Z6548,Z2664,Z2664⟩,⟨Z3455,Z7095,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3733,(R Z7249 u82 82),(R u20 Z153 20)⟩,⟨Z1025,Z5346,Z1025,Z1025⟩,⟨Z1912,Z6095,Z1912,Z1912⟩,⟨(R u49 Z2921 49),(R Z6737 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4145 u32 32) u96 96),(R (R Z7440 u46 46) u94 94),(R u79 Z340 79)⟩,⟨Z1256,(R Z5556 u102 102),Z1256,Z1256⟩,⟨(R Z2212 u44 44),(R Z6226 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6845 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4755,(R Z7689 u94 94),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5746 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6438 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6976,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5012 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z5983,Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6588 u46 46),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R Z7127 u94 94),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37734 ok37734)
