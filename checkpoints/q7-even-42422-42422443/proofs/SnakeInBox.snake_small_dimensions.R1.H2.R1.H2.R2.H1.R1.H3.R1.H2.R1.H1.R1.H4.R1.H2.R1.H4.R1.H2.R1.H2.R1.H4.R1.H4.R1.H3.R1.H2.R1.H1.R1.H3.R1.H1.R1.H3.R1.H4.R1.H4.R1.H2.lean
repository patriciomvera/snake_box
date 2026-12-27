import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s29458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 120953527566384) (lf 57349)) (node (lf 1400875) (lf 1116978477548503068) (lf 1400875) (lf 1400875)) (node (lf 7583965257) (lf 8855446061760190873654) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 7674611221371986198536) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2885902347) (lf 107213926858796) (lf 1098981670956924988) (lf 2885902347)) (node (lf 92484965266054652776169490) (lf 963862685005971496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711950549) (lf 860277698713649172) (lf 16711950549) (lf 16711950549)) (node (lf 70926889492541) (lf 846758097833033748) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 107214598160438) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 963864884029227052) (lf 8120639529) (lf 8120639529)) (node (lf 1827031) (lf 860285396771553322) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 801730900873592868) (lf 3326211) (lf 3326211))) (node (node (lf 999903581216882830) (lf 1117024662070427760) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 16711983273) (lf 891820491177246788) (lf 16711983273) (lf 16711983273)) (node (lf 3342661) (lf 936839989206581286) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 107212853116956) (lf 7453331383668640809016) (lf 1335435)) (node (lf 8633913991695816810658) (lf 9150593952646429409308) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361344659) (lf 1117009263874179144) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 7674674271766769500168) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239499) (lf 1135001675037114412) (lf 990899677409542212) (lf 3154239499)) (node (lf 33538661834789) (lf 9150548923247225389096) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855771) (lf 1004411578487455764) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 7748461254658811691028) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 9150539918246993887276) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 122608834625584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 9002857874867945439268) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414891845003001860) (lf 6715389547731715719196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 963872580610506804) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772246187) (lf 108864469827654) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 7674692304856976687146) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 1135014318951071772) (lf 7674755362948341383224) (lf 1351813)) (node (lf 103915460059301) (lf 783718697629237288) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327135043605) (lf 8265123246295321624660) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 8117450172732132589576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 981880387217866798) (lf 9002956974950468698186) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8855220876281263800364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 860290893927120932) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 9002947938064399990804) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 136352529055816) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 837765192095268910) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 936853737799548978) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 8117504231320823922724) (lf 3195179) (lf 3195179))) (node (node (lf 88859811084653856798556166) (lf 7895990175650529263644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181295691) (lf 138546787237940) (lf 7181295691) (lf 7181295691)) (node (lf 1080995317913796782) (lf 1099000918718709842) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3473761) (lf 882806686598234160) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 954870334661230632) (lf 7748524327043827548220) (lf 13355901063)) (node (lf 131403384938639) (lf 963862685005807656) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 105012487651336) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 6272631656766815633428) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981059645083369476) (lf 13086867508) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 819749695416352812) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 860280998456541222) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 7674611236765148987428) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 1117009268907638868) (lf 270363) (lf 270363)) (node (lf 1135011022429847708) (lf 7822257252446690033710) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986798631) (lf 1004417078461595704) (lf 7986798631) (lf 7986798631)) (node (lf 3506487) (lf 828753598149492774) (lf 3506487) (lf 3506487))) (node (node (lf 31339370061863) (lf 819740898920677404) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495254456089575498) (lf 1117024657037197364) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 7718199347) (lf 7231862342004387381256) (lf 7718199347) (lf 7718199347)) (node (lf 3506545) (lf 107759387836464) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 90119) (lf 3359103) (lf 7305739413381651562546) (lf 90119)) (node (lf 32438747488267) (lf 1080949679992717340) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079633) (lf 1008908577555464250) (lf 16175079633) (lf 16175079633)) (node (lf 112434676543674628493180980) (lf 891787497708060680) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1663115) (lf 94568939323436) (lf 8117459212916736180292) (lf 1663115)) (node (lf 133603213631667) (lf 1116985074618269736) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354475983060) (lf 860280997248581652) (lf 136354475983060) (lf 136354475983060)) (node (lf 68726792364093) (lf 81371108605972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416376981) (lf 1008906383028650038) (lf 12416376981) (lf 12416376981)) (node (lf 136351858475176) (lf 1116987273641525292) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 909832139498405930) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227913) (lf 7305739405685070168100) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 6420223628153316507676) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9298167915131978907694) (lf 1663171) (lf 1663171)) (node (lf 131956832239784) (lf 1004417079266902084) (lf 131956832239784) (lf 131956832239784)) (node (lf 3408201) (lf 828755793683021866) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 107212853280796) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 1417261) (lf 774711498374479912) (lf 1417261) (lf 1417261)) (node (lf 8929206032956583854226) (lf 1080987063388209224) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 9002839845076273135624) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433743) (lf 819750800632234030) (lf 8117477228414757322822) (lf 1433743)) (node (lf 64324987412517) (lf 9150593959243499175976) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 9002857866071852417044) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 9150548925446248644652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 115461539381296) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 7748515306650433257508) (lf 3522847) (lf 3522847))) (node (node (lf 1026915284316102818) (lf 7895981168451274506268) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821732469624815622) (lf 1116994970222805044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 1004423676739420234) (lf 8389501029) (lf 8389501029)) (node (lf 3408215) (lf 7674728333653995716650) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 878297596123529256) (lf 8117504242315940200504) (lf 13221798021)) (node (lf 103365704237220) (lf 783718699374067752) (lf 103365704237220) (lf 103365704237220)) (node (lf 12544308438262509764628) (lf 9150593986731289870426) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756607032) (lf 7674737322161552801800) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 1098992666073202768) (lf 12013723795)) (node (lf 31339772796951) (lf 837764092583641132) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402717) (lf 1004411579561197604) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 1098959680724369428) (lf 2056383) (lf 2056383))) (node (node (lf 10478164998020239958042) (lf 119859854393422) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107741) (lf 1008901980485484590) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 990896933328093234) (lf 7315693605) (lf 7315693605)) (node (lf 3440943) (lf 990882085223497764) (lf 3440943) (lf 3440943))) (node (node (lf 127005338443943) (lf 819740897712701468) (lf 127005338443943) (lf 127005338443943)) (node (lf 119860392116362) (lf 1080980466318344244) (lf 119860392116362) (lf 119860392116362)) (node (lf 13577380161132323242064) (lf 6051198663690790535176) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162467) (lf 945857082320945200) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188972292462395396) (lf 1008898686447255592) (lf 7674755365147364638780) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 1116985074618105896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1004403881100640264) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 6936714443421567451156) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408787) (lf 119859854393396) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520916) (lf 860288695038050342) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056881) (lf 846766893926055972) (lf 1056881) (lf 1056881))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 963865983540854830) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 1098983324787834936) (lf 1892551) (lf 1892551)) (node (lf 3506491) (lf 9002857875967457067046) (lf 3506491) (lf 3506491))) (node (node (lf 26940786647049) (lf 9150404801462079504412) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 8264979114614571089974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 738665112927502344) (lf 16443662515) (lf 16443662515)) (node (lf 3309941) (lf 108858899480624) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 9002857882564526833714) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 9298113862040845713436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 9150548933142830039098) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 990866690986606600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624500363) (lf 963864889196724268) (lf 7748542345840383574084) (lf 13624500363)) (node (lf 1089973376620322978) (lf 1080956277062484008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104575551798932480008470554) (lf 1004400583371014164) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 7305712375291212873748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515671) (lf 1135007172595253302) (lf 1515671) (lf 1515671)) (node (lf 11585104750433446281242) (lf 1008900880974069804) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248821469) (lf 1098983323848310826) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 9002839860469435924516) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 756690504540028956) (lf 1351843) (lf 1351843)) (node (lf 6778691653) (lf 963870381587218484) (lf 6778691653) (lf 6778691653)) (node (lf 1925227) (lf 1004423676336767044) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 936842186350526506) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 954870333855924252) (lf 8117450199120411656248) (lf 4630585349)) (node (lf 33538124898341) (lf 774711500119310376) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045651) (lf 1135039055815114824) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 7674692286165279014920) (lf 16577880279) (lf 16577880279))) (node (node (lf 1712271) (lf 95668450951214) (lf 9002947965552190685254) (lf 1712271)) (node (lf 64325524332597) (lf 6715398563727063498796) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321755) (lf 1099000914557960212) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 7748515297854340235284) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 116559171977288) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 9150566939844758159404) (lf 4094124085) (lf 4094124085)) (node (lf 1892547) (lf 134155384815664) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 7674737337554715590692) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 123151745351732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 945870283775557712) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 891806191956049962) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 878301994170105896) (lf 990893080339775544) (lf 4765048839)) (node (lf 25841409253391) (lf 8855220874082240544808) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206611) (lf 107764958093380) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130745) (lf 909801898767892488) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 11437233557518980268054) (lf 963864884029063212) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6241820701) (lf 1004417077119418404) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 7674593222366639472676) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 136352529055822) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714816837451367415836) (lf 6863008546213539004462) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2007269) (lf 860290895269298232) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 846767993437683750) (lf 3162419) (lf 3162419))) (node (node (lf 8486322024707362447522) (lf 954848888547082268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315529803) (lf 1008923970718318644) (lf 7315529803) (lf 7315529803)) (node (lf 16175194321) (lf 7674512142180183867400) (lf 16175194321) (lf 16175194321)) (node (lf 3244397) (lf 936852081955274800) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188989886728839174) (lf 1116999921246863400) (lf 7748569363040101335100) (lf 1188989886728839174)) (node (lf 3288703017) (lf 8264961092519480180776) (lf 3288703017) (lf 3288703017)) (node (lf 14430134423) (lf 1004410478170505224) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 7748371182666264117268) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 136350381572148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 837764093523214380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763703452) (lf 909832139229970470) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050849) (lf 990882084149395492) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 1008926174237950042) (lf 1269903) (lf 1269903)) (node (lf 8657510449) (lf 1116988373153153070) (lf 8657510449) (lf 8657510449)) (node (lf 16577781959) (lf 1004411581171810364) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 8117450189224807006246) (lf 3375425) (lf 3375425))) (node (node (lf 11342766245) (lf 8264979100320919928860) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 1116992771199664182) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 7231871349203642138632) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 111057922768944) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 878296495806578716) (lf 9002902918560800620594) (lf 1204359)) (node (lf 129205167038635) (lf 9298122869240100470812) (lf 129205167038635) (lf 129205167038635)) (node (lf 133604958691475) (lf 123151745400904) (lf 133604958691475) (lf 133604958691475)) (node (lf 1117027414004498644) (lf 6936804508817045258248) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1417349) (lf 1008913530458210348) (lf 936856481880997956) (lf 1417349)) (node (lf 33538930286643) (lf 8855392010868080934952) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 1004406080929234964) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 9002812830075578630164) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1515657) (lf 102265520767034) (lf 1515657) (lf 1515657)) (node (lf 103916399583387) (lf 7896161321232462676012) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 103360468844592) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 7674692301558441803812) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 8855193845887406506012) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 1116992771199516724) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 1099000917779185732) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7453313361573549899818) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122437) (lf 1008895937198424092) (lf 7748524324844804292664) (lf 1122437)) (node (lf 59926672416805) (lf 8264916056523206393896) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158293) (lf 1080987063388209230) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 954858789453594670) (lf 7748569370736682729546) (lf 1204243)) (node (lf 33538661720085) (lf 7822203208151649861676) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605909) (lf 860285396368900132) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 9002902902068126203924) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 123156241842248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 1004406082942500914) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 7748542328248197529636) (lf 3211559) (lf 3211559))) (node (node (lf 30239724199943) (lf 6862972507520915324956) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120437257) (lf 116553870327860) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 990907379560972370) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 1098971775352274986) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 107213658587176) (lf 8117450201319434911804) (lf 13355786375)) (node (lf 11142328842320922066958) (lf 837761893560385576) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443482325) (lf 860277697908342792) (lf 16443482325) (lf 16443482325)) (node (lf 2105593) (lf 8117513223126915891208) (lf 2105593) (lf 2105593))) (node (node (lf 46731190509573) (lf 107214866432052) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512780695877238806) (lf 1116987273641361452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139103322218715) (lf 105014367191076) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 6789167521225479897124) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832345237) (lf 981901280086278228) (lf 14832345237) (lf 14832345237)) (node (lf 139100905906333) (lf 7896026214343152943150) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547813) (lf 891817741928415288) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 6936777503711955402790) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 1080949679992504348) (lf 1384489) (lf 1384489)) (node (lf 7315529797) (lf 1117012562409111604) (lf 7315529797) (lf 7315529797)) (node (lf 7852679251) (lf 738665108900970504) (lf 7852679251) (lf 7852679251)) (node (lf 3375473) (lf 909834881834975280) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122437) (lf 878297596391964716) (lf 945859283089244220) (lf 1122437)) (node (lf 1466419) (lf 8264979106917989695528) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 990896930509520904) (lf 1761493) (lf 1761493)) (node (lf 9298289549712696230074) (lf 7453232284685629177876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237127) (lf 138551552344116) (lf 1237127) (lf 1237127)) (node (lf 3825655849) (lf 9150422824656682041388) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 105014501408806) (lf 778327) (lf 778327)) (node (lf 1157563659344281824) (lf 6936777502612443775012) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 1441222253261226016) (lf 1008901980485697582) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16175128745) (lf 105015977803836) (lf 16175128745) (lf 16175128745)) (node (lf 3506497) (lf 891803992932794406) (lf 3506497) (lf 3506497))) (node (node (lf 12416524453) (lf 954848888547246108) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 8265105215404137693238) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306159701) (lf 747672312182259720) (lf 66528306159701) (lf 66528306159701)) (node (lf 3187075) (lf 114356457701424) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 1098999263142838320) (lf 90117)) (node (lf 32438747504683) (lf 1134992876326420508) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 9150593966940080570422) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389332) (lf 765686710691774472) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033517067) (lf 819749701120606252) (lf 7453376426261984362564) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 981877083783888936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843413) (lf 1004392886789505044) (lf 1843413) (lf 1843413)) (node (lf 68727329366109) (lf 882786895388868628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 981879282807144492) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 860288695306485802) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 1135039060579942512) (lf 270365) (lf 270365)) (node (lf 680003) (lf 9150548926545760272430) (lf 680003) (lf 680003)) (node (lf 16712081577) (lf 909834889686761540) (lf 16712081577) (lf 16712081577)) (node (lf 3162439) (lf 9002947947960004640806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 7674692312553558081592) (lf 1597579)) (node (lf 8633859947400709554314) (lf 9298167905236374257692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056162730178) (lf 1135023662652096584) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 7748461248061741924360) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 95668450787374) (lf 9003002007648207601732) (lf 5301985295)) (node (lf 33538661834773) (lf 8265123222106065813544) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 909832138022010900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 9002839851673342902292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 9298113870836938735660) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 122609103093808) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 7305793448880598712356) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044026257412) (lf 6862963500321660567580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 43435608825863) (lf 981886979388424244) (lf 43435608825863) (lf 43435608825863)) (node (lf 1126030764498567338) (lf 1099000917913403462) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424597) (lf 846770195682263082) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 774711505823563816) (lf 8117477220718175928376) (lf 1613957)) (node (lf 11611234469) (lf 6715398561528040243240) (lf 11611234469) (lf 11611234469)) (node (lf 12544308438262509879364) (lf 8265123247394833252438) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515448) (lf 882780301003620360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 990902975944425546) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 9150368781461153497132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510321749) (lf 1004406082002976804) (lf 6510321749) (lf 6510321749)) (node (lf 2056439) (lf 8117513229723985657876) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962132) (lf 138551552344136) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107765) (lf 95662343880750) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1004417078058942514) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 936838889694953508) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 8264925057125391384604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214667) (lf 963886874261880884) (lf 5302214667) (lf 5302214667)) (node (lf 1974385) (lf 122610311331932) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 891813885987192880) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 963862690173468712) (lf 8117459208518689669180) (lf 13356032135)) (node (lf 855780147877691534) (lf 981877083783725096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 122604673695752) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 738671705970737172) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371454885892) (lf 116559171977268) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 7822239236948668891180) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218709) (lf 105014500917286) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 765702103854563364) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 1135023667417153620) (lf 270359) (lf 270359)) (node (lf 1135011022429847708) (lf 8264979110216524578862) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6912794663) (lf 945860937456959544) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7453331373773036159014) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 819740899323330588) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089575492) (lf 1135039055815114804) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 1098986069003108400) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 7674674294856513683506) (lf 155655)) (node (lf 58827831894059) (lf 1116978477548552220) (lf 58827831894059) (lf 58827831894059)) (node (lf 16107962577) (lf 1116994970222968890) (lf 16107962577) (lf 16107962577)) (node (lf 139104664576213) (lf 909801896485978120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476787339) (lf 107213927022636) (lf 891820485607211076) (lf 11476787339)) (node (lf 133602945163411) (lf 1134999473396187176) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 105013292957716) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 1098959680723877908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237141) (lf 1008913531129298998) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 1135001672419442732) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 945860936517435434) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 7453313358275015016484) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 756690502795198492) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 837769590141796404) (lf 1728707) (lf 1728707)) (node (lf 136354878750888) (lf 945863686705791044) (lf 136354878750888) (lf 136354878750888)) (node (lf 3490121) (lf 846770192460939306) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 89620667285532) (lf 7453367412465659838520) (lf 1089541)) (node (lf 26941055131685) (lf 6715389554328785485864) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056095482002) (lf 1117015860944044104) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 7231970428395444469768) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 909835983628353606) (lf 11745222795)) (node (lf 64324987412501) (lf 9298167911833444024360) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 990896931314827284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 7305793440084505690132) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 9298122878036193493036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 122609640030256) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 8117450188125295378468) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 8043555121041219354652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121538) (lf 1135009369000722484) (lf 126458200121538) (lf 126458200121538)) (node (lf 8389500973) (lf 111063493083210) (lf 8389500973) (lf 8389500973)) (node (lf 3424599) (lf 882798992701292586) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 92369915904040) (lf 936849884811231288) (lf 1105927)) (node (lf 1433647) (lf 7822203205952626606120) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 9298167939321234718810) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 891787500258377736) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 9003002015344788996178) (lf 14161207443)) (node (lf 65424767508531) (lf 94562832252972) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 909832139095752740) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 747687701318516772) (lf 2023663) (lf 2023663))) (node (node (lf 10478164998020038606868) (lf 123156241842254) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570810925) (lf 1080959575597154350) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 105015306715186) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 9003001990056021557284) (lf 3506479) (lf 3506479))) (node (node (lf 100616656707719) (lf 837755296490618908) (lf 100616656707719) (lf 100616656707719)) (node (lf 128656485138570) (lf 1117009263874179124) (lf 128656485138570) (lf 128656485138570)) (node (lf 111225898279995991998988336) (lf 6567707497755597504520) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309923) (lf 101162317971504) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188989884648439812) (lf 1008913530189774888) (lf 8117477222917199183932) (lf 1188989884648439812)) (node (lf 3288719405) (lf 1134999473396023336) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856248672278) (lf 860290892048072712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 7231862348601457147924) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 123156241842228) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 8855256905078282829868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329564) (lf 860290894061338662) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056865) (lf 882795691481890852) (lf 1056865) (lf 1056865))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 981880382318772270) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 1099000916973879352) (lf 1892519) (lf 1892519)) (node (lf 3522875) (lf 7453367402570055188518) (lf 3522875) (lf 3522875))) (node (node (lf 31338833158153) (lf 837755297430192156) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 9150422830154240180278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 1098987168514752560) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 107214597963811) (lf 7305793456577180106802) (lf 1335429)) (node (lf 102816082665643) (lf 8043744272225569259548) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953392339) (lf 9150566947541339553850) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 74774038839304) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286283) (lf 981879287706239020) (lf 8117477227315245695044) (lf 1286283)) (node (lf 1089971177395601554) (lf 1116985074618318888) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 860288693830090772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 7453286327881157722132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416360585) (lf 1135014320695902262) (lf 12416360585) (lf 12416360585)) (node (lf 11585104750433446215706) (lf 1080958476085739564) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17248821457) (lf 105015306240048) (lf 17248821457) (lf 17248821457)) (node (lf 3293461) (lf 7231970443788607258660) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 7822176177757792567324) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 981884780365135924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 107764958199876) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 93465736511530) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 882806689282687032) (lf 2483200005)) (node (lf 59926403964965) (lf 7822194198753371848744) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1135043453861691464) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 8117414143935113560072) (lf 16577880247) (lf 16577880247))) (node (node (lf 14026924169) (lf 107214061240366) (lf 8117513257211776352326) (lf 14026924169)) (node (lf 31339638464533) (lf 6862972516317008347180) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 860278799299035172) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 8117450179329202356244) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 116561319460936) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 8855446056262632734764) (lf 4094124077) (lf 4094124077)) (node (lf 1892515) (lf 860288695843356722) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7748524313849688014884) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 131948912115764) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 1004418179583852624) (lf 7584210991) (lf 7584210991)) (node (lf 3473755) (lf 8117504234619358806058) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 837761900606865448) (lf 7305793462074738245692) (lf 9597689991)) (node (lf 61026049810471) (lf 9150368779262130241576) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 134153237332063) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018101) (lf 8117504215927661133832) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 100066497314868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968695334) (lf 981879282806980652) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718556701) (lf 945860936114782244) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 8117315080136474017828) (lf 1958079) (lf 1958079))) (node (node (lf 12684861595) (lf 138551552344142) (lf 12684861595) (lf 12684861595)) (node (lf 103916399599773) (lf 819750794525327406) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876165) (lf 1004406083345154104) (lf 1876165) (lf 1876165)) (node (lf 3195187) (lf 936839987327270950) (lf 3195187) (lf 3195187))) (node (node (lf 8486285992611741450374) (lf 963856087936040988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 1117010363385823284) (lf 6241738821) (lf 6241738821)) (node (lf 17248952529) (lf 7748299118475156291592) (lf 17248952529) (lf 17248952529)) (node (lf 3309933) (lf 103361341259824) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188989886728839172) (lf 1134999476013858856) (lf 8117504244514963456060) (lf 1188989886728839172)) (node (lf 7583703085) (lf 9150404808059149271080) (lf 7583703085) (lf 7583703085)) (node (lf 16577650887) (lf 1004413776705437704) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 738671709997269012) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 136352529055796) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7822257251347178405932) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 1004417077253636134) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018097) (lf 90167201628196) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 1441222253529727024) (lf 1135002771931070510) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577781927) (lf 909832140706365500) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 882796793678037030) (lf 3408193) (lf 3408193))) (node (node (lf 12416524455) (lf 8855274910680699322396) (lf 12416524455) (lf 12416524455)) (node (lf 5436465225) (lf 1008906378532208694) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 7453232278088559411208) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 1098989367538040880) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 9002947954557074407474) (lf 1335431)) (node (lf 102816082649227) (lf 8265123215508996046876) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 131948912164936) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 7231952413996934955016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1417373) (lf 1080971124496269356) (lf 9002947964452679057476) (lf 1417373)) (node (lf 31339638579237) (lf 9150539916047970631720) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 882810540257738772) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224522429) (lf 6936804515414115024916) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101165137297544) (lf 107214866595898) (lf 101165137297544) (lf 101165137297544)) (node (lf 138001394393259) (lf 8043735273822407524396) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 107764957872176) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 7748479277853414228004) (lf 3440925) (lf 3440925))) (node (node (lf 88253503491431971867082756) (lf 9150341751067296202780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 1135007169977434164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 1004413780866187334) (lf 16040943787) (lf 16040943787)) (node (lf 3244369) (lf 7674674290458467172394) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 1008913529384468508) (lf 8117459206319666413624) (lf 11074084997)) (node (lf 59927477755949) (lf 8855211866882985787432) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045637) (lf 1117015860944044110) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 7453367386077380771848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 954870335063883822) (lf 8117504252211544850506) (lf 3422724115)) (node (lf 64325524299813) (lf 7895990184446622285868) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398294557) (lf 1004400584444756004) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 7748542319452104507412) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 123158389325896) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 8117477209723059650596) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 783712101901647900) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477224663142154308) (lf 117653516173364) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194287) (lf 115461539594322) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 846774590507466800) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 92369916117032) (lf 882808888305942588) (lf 11208351879)) (node (lf 96218744414351) (lf 92363808997416) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 1004392885984198664) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 9002956938666584981512) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801187861) (lf 10939334708) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1135001672419278892) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 122606553235492) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 6936741473815424745508) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 1008922875703066708) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916332482716) (lf 8264961095818015064110) (lf 103916332482716) (lf 103916332482716)) (node (lf 15369543845) (lf 1004411580903374904) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 7231952430489609371686) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663461) (lf 1116978477548339228) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628113) (lf 1135026961187029044) (lf 7315628113) (lf 7315628113)) (node (lf 7852679219) (lf 6567779555349635563528) (lf 7852679219) (lf 7852679219)) (node (lf 3408241) (lf 936856480001851440) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11342520453) (lf 94561490010147) (lf 9002956967253887303740) (lf 11342520453)) (node (lf 32439284441139) (lf 8855274917277769089064) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711950551) (lf 105012488142856) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 7748380189865518874644) (lf 2072701) (lf 2072701))) (node (node (lf 1499287) (lf 878304194132918326) (lf 1499287) (lf 1499287)) (node (lf 8120639543) (lf 9297996777246626889772) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 7231925407792333471780) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1080987068958376032) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 1080959575597367342) (lf 1597507) (lf 1597507)) (node (lf 16711999657) (lf 122608163848252) (lf 16711999657) (lf 16711999657)) (node (lf 3522881) (lf 7674755353052736733222) (lf 3522881) (lf 3522881))) (node (node (lf 11342749833) (lf 981870486714122268) (lf 11342749833) (lf 11342749833)) (node (lf 62127843434569) (lf 9150548930943806783542) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867093) (lf 765686706665242632) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 1098992666072973360) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 134148204101680) (lf 155653)) (node (lf 32438613270539) (lf 963856087936253980) (lf 32438613270539) (lf 32438613270539)) (node (lf 62128917192777) (lf 1008908577555415098) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389300) (lf 828737101985349640) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269899) (lf 878301994438541356) (lf 7674737355146901635140) (lf 1269899)) (node (lf 92487031319405306755432466) (lf 1008898681950765096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2040021) (lf 860278798225293332) (lf 2040021) (lf 2040021)) (node (lf 68727329366077) (lf 945837291111579668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 1008900880974020652) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695248) (lf 860290894329774122) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178761) (lf 6936804524210208047140) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 1135043458626453624) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 8855446057362144362542) (lf 1614019) (lf 1614019)) (node (lf 136355549855972) (lf 1004413780731969604) (lf 136355549855972) (lf 136355549855972)) (node (lf 3293511) (lf 9002956955159259398182) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 878304192388087836) (lf 846777892263657528) (lf 1335443)) (node (lf 8633913990596238000266) (lf 9298275991627431346204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 1117010363385823304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 8117396129536604045320) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171595) (lf 95662008336430) (lf 1098986069003436100) (lf 1171595)) (node (lf 64325524299827) (lf 8855419032465845207080) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 1004417076045676564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 7674692292762348781588) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 1008908582051905594) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 8265105209906579554348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 114362027737136) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 7453367401470543560740) (lf 3440927) (lf 3440927))) (node (node (lf 125905692598437) (lf 774704902646890524) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 1008908577555300404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389533805) (lf 1004417079669555274) (lf 8389533805) (lf 8389533805)) (node (lf 3490133) (lf 9002857878166480322602) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 878296496611885096) (lf 909828287046959160) (lf 11074183301)) (node (lf 12684992683) (lf 6862972514117985091624) (lf 12684992683) (lf 12684992683)) (node (lf 12544200348022960848916) (lf 8855446079352376918102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693419988264583224) (lf 9002893888271801679880) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 9003002010946742485066) (lf 12013707411)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 882810541331480612) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 9002956945263654748180) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875818004) (lf 116561319460942) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4094009373) (lf 95662746533934) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 945860937054306354) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 9002947946860493013028) (lf 3391789) (lf 3391789))) (node (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181393995) (lf 981901273039798324) (lf 7181393995) (lf 7181393995)) (node (lf 70926084186161) (lf 1098999268176199772) (lf 70926084186161) (lf 70926084186161)) (node (lf 3514795) (lf 909828284765110320) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 963877533915988008) (lf 891816087560699964) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 1008898681950601256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 860285394489851912) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 6567779561946705330196) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645553156100) (lf 116561319460916) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 860285396503117862) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056889) (lf 9002776810074652622884) (lf 1056889) (lf 1056889))) (node (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 138551150084252) (lf 8855274920576303972398) (lf 138551150084252) (lf 138551150084252)) (node (lf 1958119) (lf 1004418177973239864) (lf 1958119) (lf 1958119)) (node (lf 3391803) (lf 7674692302657953431590) (lf 3391803) (lf 3391803))) (node (node (lf 31338833174537) (lf 7896026204447548293148) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 1135043453861691444) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 7674584199774221926408) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 936857579513495600) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622626) (lf 8043735265026314502172) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 8043744288718243676218) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 936823494652854280) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 94568939372588) (lf 9002902928456405270596) (lf 11476885643)) (node (lf 133603213598867) (lf 954855485617061928) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 122605479002132) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 6936777493816350752788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416376969) (lf 1080971125167358006) (lf 12416376969) (lf 12416376969)) (node (lf 33539064487979) (lf 954857684640317484) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450596896) (lf 990896932791222314) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326217) (lf 7674674287159932289060) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 6715371533333206204444) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 100060390408244) (lf 1613893) (lf 1613893)) (node (lf 136355549855912) (lf 1004418178778546244) (lf 136355549855912) (lf 136355549855912)) (node (lf 3391821) (lf 882798990016774186) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 107212853329948) (lf 7674728341350577111096) (lf 1409359877)) (node (lf 33538393350187) (lf 6862963506918730334248) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 1135030259721961544) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7305757404690416893960) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 837765199141748782) (lf 7748569368537659473990) (lf 11745222791)) (node (lf 33538930286629) (lf 9298239969427482083368) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 105013293449236) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 7453367392674450538516) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 8265123224305089069100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 12818677808) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 882795694166409252) (lf 3195173) (lf 3195173))) (node (node (lf 1026913085091496068) (lf 8264916049926136627228) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117661100425350) (lf 116553870278708) (lf 117661100425350) (lf 117661100425350)) (node (lf 110016824881924623630630956) (lf 122609103372362) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490135) (lf 7453376411968333201450) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617319431) (lf 107213658423336) (lf 9002947957855609290808) (lf 2617319431)) (node (lf 26941189349415) (lf 7895990182247599030312) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 9150666047623862812768) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 7674755336560062316552) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 1116988376039227438) (lf 1098999263142969436) (lf 12013756563)) (node (lf 30239992635415) (lf 94563234906156) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 1004413778584485924) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 6789149506826970382372) (lf 2023647) (lf 2023647))) (node (node (lf 10478164998020239958036) (lf 123158389325902) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723570810909) (lf 1116988373152989230) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 1098983324385181746) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 1098968476817391652) (lf 3211569) (lf 3211569))) (node (node (lf 100617059360903) (lf 85766739230748) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 1135023662652096564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323012656) (lf 7231790284410349322248) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3342691) (lf 882808885621522480) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205152082650513412) (lf 1080956280485314600) (lf 909830486070214716) (lf 9740205152082650513412)) (node (lf 3288719401) (lf 819747495990444072) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248573974) (lf 1004406080123928584) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 7305649324896429572116) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295474325) (lf 123158389325876) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 9150404810258172526636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298167940976811344028) (lf 1004406082137194534) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 891802890870849572) (lf 17249050873) (lf 17249050873))) (node (node (lf 10551960966120767406094) (lf 1117010368419266646) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 4094107697) (lf 1008901980485648430) (lf 4094107697) (lf 4094107697)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 7674728331454972461094) (lf 3277117) (lf 3277117))) (node (node (lf 31339370061833) (lf 837755297832845340) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 954863182198407222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 747672308155727880) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 936859778536783920) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 756694358065217564) (lf 7674728338052042227762) (lf 1597573)) (node (lf 129204361732267) (lf 8265105201110486532124) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361361107) (lf 9150593969139103825978) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863588) (lf 7231925392399170682888) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1417355) (lf 981891932693938220) (lf 9002920942854914785348) (lf 1417355)) (node (lf 1089973376418857106) (lf 7896161319033439420456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 1004403881905946644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 7674647256766074994708) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1220745) (lf 102265520717882) (lf 1220745) (lf 1220745)) (node (lf 103916399648939) (lf 1116987273641574444) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564942032) (lf 105015708942384) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 7305757420083579682852) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 7895963154052764991516) (lf 1400995) (lf 1400995)) (node (lf 125358554259650) (lf 1008906378532012084) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742763) (lf 122608700719172) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 6936777505910978658346) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630683653) (lf 981874339434151964) (lf 9002893914660080746552) (lf 4630683653)) (node (lf 59927477723179) (lf 7895981175048344272936) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 1008923970718318670) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 846751503984590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 1712265) (lf 95668451000366) (lf 990900776921169990) (lf 1712265)) (node (lf 64325255864357) (lf 783720897994670124) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 860280998322323492) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 9002893894868871446548) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 117660831105096) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 9150593961442522431532) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 1004403883919212594) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 891802893421166628) (lf 3326245) (lf 3326245))) (node (node (lf 30239321546759) (lf 783712100559470620) (lf 30239321546759) (lf 30239321546759)) (node (lf 40136939708425) (lf 136347495497780) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 1098992671106433104) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 936842188229836842) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 878304193193394216) (lf 7453367414664683094076) (lf 10134560903)) (node (lf 11142328842871013457934) (lf 9297942731852075089960) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 134704470319253) (lf 860268901815189512) (lf 134704470319253) (lf 134704470319253)) (node (lf 2040053) (lf 936823496532164616) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 107214597963828) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695318) (lf 1008900880973856812) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389369885) (lf 1004418176631062564) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 747687705345048612) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832345243) (lf 963886881576763476) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021037) (lf 819750794927980590) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876133) (lf 882810542673657912) (lf 1876133) (lf 1876133)) (node (lf 3227955) (lf 990883183661023270) (lf 3227955) (lf 3227955))) (node (node (lf 8486322021408760414342) (lf 981870486713958428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480645) (lf 1135024762163740724) (lf 7315480645) (lf 7315480645)) (node (lf 140753663541456) (lf 9002677715489687502856) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342701) (lf 1098981670956531760) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1122439) (lf 1135014319756378152) (lf 936852083834486844) (lf 1122439)) (node (lf 7583703081) (lf 837761894499958824) (lf 7583703081) (lf 7583703081)) (node (lf 14430036119) (lf 945860934235734024) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 9002749779680795328532) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 138549404860468) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 8264979109117012951084) (lf 3825655861) (lf 3825655861)) (node (lf 794719) (lf 945860936248999974) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 1098968476816900132) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 1080983770423492698) (lf 1826971) (lf 1826971)) (node (lf 1441222253529727008) (lf 963865983540903982) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15503777959) (lf 945860937725395004) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 9002893904764476096550) (lf 3440961) (lf 3440961))) (node (node (lf 11342766217) (lf 9297996768450533867548) (lf 11342766217) (lf 11342766217)) (node (lf 6510223439) (lf 8855392018564662329398) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 7674593206973476683784) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506553) (lf 945870276460675120) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 878297595318222876) (lf 1098976173398786098) (lf 1597575)) (node (lf 129205167055019) (lf 9150566931048665137180) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 138546787237960) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748884) (lf 7305739390291907379208) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 94568470102148) (lf 1116987276527599660) (lf 8117513256112264724548) (lf 94568470102148)) (node (lf 31339638579221) (lf 9298113868637915480104) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 1004410478975811604) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 7231952420594004721684) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 8265096202707324796972) (lf 138001394393243) (lf 138001394393243)) (node (lf 876647) (lf 122608700391472) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 8117414159328276348964) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414894044227608610) (lf 6420241642551826022428) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 102259413696564) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1004418178912763974) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 828755797172748330) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221568645) (lf 1116999920441557020) (lf 891813888537444408) (lf 13221568645)) (node (lf 59927477723173) (lf 9150359772062875484200) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 8855401042256591503444) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 963865988708352046) (lf 9002947967751213940810) (lf 5570207763)) (node (lf 64325524299797) (lf 8043564137036567134252) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369947) (lf 860288694903832612) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 9002920916466635718676) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025429) (lf 131954482479176) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 9298276000423524368428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 909832140035276850) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 909817291930681380) (lf 3424553) (lf 3424553))) (node (node (lf 88858040197222780681601030) (lf 783712102304301084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 123151745400884) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 122609640243282) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 97863783039024) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 107213658636328) (lf 9002893916859104002108) (lf 13355835527)) (node (lf 131403384971431) (lf 92364211650600) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 860278797419986952) (lf 14295802005) (lf 14295802005)) (node (lf 2039993) (lf 990866692060708872) (lf 2039993) (lf 2039993))) (node (node (lf 10182836931262867980292) (lf 13086818356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 6863008545114027376684) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 1098983323445657636) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 7231889378995314442276) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832607389) (lf 1008922877850550356) (lf 14832607389) (lf 14832607389)) (node (lf 138551150198956) (lf 9150404811357684154414) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 909832140437930040) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7305739406784581795878) (lf 3359031) (lf 3359031))) (node (node (lf 31338833174565) (lf 1134992876326256668) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628101) (lf 1117015860944044084) (lf 7315628101) (lf 7315628101)) (node (lf 7986896947) (lf 6789140484234552836104) (lf 7986896947) (lf 7986896947)) (node (lf 3457393) (lf 945863679390810160) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384585) (lf 94568939159596) (lf 990895279363031100) (lf 1384585)) (node (lf 32439284424723) (lf 92364211814440) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843415) (lf 1098983321566609416) (lf 1843415) (lf 1843415)) (node (lf 68727732084845) (lf 9002758786880050085908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1761431) (lf 100066497462326) (lf 1761431) (lf 1761431)) (node (lf 3825639465) (lf 94563235069996) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 1099000915765919782) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 7305712384087305895972) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 1117015865977405536) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 1116988373153202222) (lf 565315) (lf 565315)) (node (lf 16712081637) (lf 1098983325056270396) (lf 16712081637) (lf 16712081637)) (node (lf 3547567) (lf 909818391442309158) (lf 3547567) (lf 3547567))) (node (node (lf 12416524425) (lf 1008892084880998428) (lf 12416524425) (lf 12416524425)) (node (lf 62128917192783) (lf 8265123229802647207990) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867061) (lf 6936741458422261956616) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375485) (lf 115455969345584) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 6936804531906789441586) (lf 286725)) (node (lf 58827831877675) (lf 1008892084881047580) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771784) (lf 1116994970222919738) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 112434528969722038816768052) (lf 882780298319101960) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1400971) (lf 837764099630121004) (lf 7748524331441874059332) (lf 1400971)) (node (lf 102816619585683) (lf 1080956277062434856) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040033) (lf 1004393986301149204) (lf 2040033) (lf 2040033)) (node (lf 68727329235005) (lf 990873288056373268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 1080958476085690412) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 882810541734133802) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 7231952429390097743908) (lf 3211529) (lf 3211529))) (node (node (lf 794657) (lf 6346436651858344083484) (lf 794657) (lf 794657)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 1117024664420122792) (lf 936856487451033668) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3375433) (lf 990883184735125542) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597587) (lf 89620667236380) (lf 9002857885863061717048) (lf 1597587)) (node (lf 8633913991695749628042) (lf 6420241649148895789096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 1008926169741606984) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 828737105475076104) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171591) (lf 107214061076526) (lf 7748542346939895201862) (lf 1171591)) (node (lf 29140480991253) (lf 8855446054063609479208) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 945860935041040404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 846758101054357524) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361555) (lf 1008913531397734458) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 8855401020266358947884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 122609505796144) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7674728330355460833316) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130181) (lf 7822194192156302082076) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 1080966172666970164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 1004418179181199434) (lf 7584194605) (lf 7584194605)) (node (lf 3359063) (lf 7305793452179133595690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 783718705078321192) (lf 7748569360841078079544) (lf 13221666949)) (node (lf 12684992677) (lf 783718698971414568) (lf 12684992677) (lf 12684992677)) (node (lf 12544308438262509879316) (lf 9150593984532266614870) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623416) (lf 7453376393276635529224) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 9003002014245277368400) (lf 14161191059)) (node (lf 31339772796967) (lf 819749693805723692) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 1004410480049553444) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 9003001981259928535060) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 117660831105102) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 954858784151732270) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 1004418177570586674) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 9002956954059747770404) (lf 3359023) (lf 3359023))) (node (node (lf 96218610196615) (lf 9150368772665060474908) (lf 96218610196615) (lf 96218610196615)) (node (lf 128657491845314) (lf 1008922871206674484) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129722499121) (lf 134153237332076) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539297) (lf 936849882931986480) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 981891932425502760) (lf 9002902924058358759484) (lf 1122313)) (node (lf 1071961176664260750) (lf 1080956277062271016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 860288693024784392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 6789140490831622602772) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312403) (lf 117660831105076) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 8043600165833586163756) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053717661) (lf 1004400584578973734) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 828752495148138532) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 1008923975214694486) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 95662746697774) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 105015709368376) (lf 2023655) (lf 2023655)) (node (lf 3440955) (lf 846767996659007526) (lf 3440955) (lf 3440955))) (node (node (lf 31339370061861) (lf 8264961085922410414108) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028331806791) (lf 7822257256844736544822) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 8117306057544056471560) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 945864778902454320) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 7674692309255023198258) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 8265096193911231774748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 8265105217603160948794) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 945830694041813000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624369291) (lf 954870334929666092) (lf 7674755369545411149892) (lf 13624369291)) (node (lf 837769598262853778) (lf 1008898681950814248) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694859) (lf 860285395295158292) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 7231925398996240449556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237129) (lf 1116999922186387510) (lf 1237129) (lf 1237129)) (node (lf 67623924949035) (lf 963864884029276204) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305041) (lf 105014769844266) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 828752498637864996) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 756690504137375772) (lf 417827) (lf 417827)) (node (lf 5704851525) (lf 954863182198259764) (lf 5704851525) (lf 5704851525)) (node (lf 136355549839528) (lf 990899682979577924) (lf 136355549839528) (lf 136355549839528)) (node (lf 3457357) (lf 891806189405732906) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 954852741669879836) (lf 7748515317645549535288) (lf 2483101701)) (node (lf 59926672416811) (lf 774711499716657192) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995625029) (lf 1117024657037197384) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 7453331357280361742344) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171593) (lf 878304193596047406) (lf 936857581392625734) (lf 1171593)) (node (lf 33538930286613) (lf 783720896652492844) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817045) (lf 1098983322371915796) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 7674728321559367811092) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 13086867528) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8855419034664868462636) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 134153237332016) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9002893903664964468772) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284114751620) (lf 8855211860285916020764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457193447558) (lf 119852807815220) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 1098989372571549770) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 7674737340853250474026) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 819747502097350696) (lf 9002956965054864048184) (lf 4764803079)) (node (lf 61026184060971) (lf 8264925063722461151272) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 105013293342740) (lf 14295916693) (lf 14295916693)) (node (lf 2040055) (lf 8117477194329896861704) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 954857684640104492) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 936853736860024868) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 6936723459416915230756) (lf 2023615) (lf 2023615))) (node (node (lf 10537361557) (lf 131954482479182) (lf 10537361557) (lf 10537361557)) (node (lf 68723570745373) (lf 1135002771930906670) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 1099000916571226162) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 828753594659766310) (lf 3244337) (lf 3244337))) (node (node (lf 6715398561535624495238) (lf 85767141883932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436432453) (lf 981902372551442484) (lf 5436432453) (lf 5436432453)) (node (lf 13577380161132188794928) (lf 7453151213295266594824) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3178861) (lf 909830483788398640) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740205152082650513412) (lf 1080971124227833896) (lf 9002920938456868274236) (lf 9740205152082650513412)) (node (lf 7583703087) (lf 7896026211044618059816) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 882810539452432392) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 7674584206371291693076) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408773) (lf 131954482479156) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 9297978762848117375020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 882810541465698342) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 936838887815643172) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 1135024766928781398) (lf 1269911) (lf 1269911)) (node (lf 3825606689) (lf 1080959575597318190) (lf 3825606689) (lf 3825606689)) (node (lf 16040911015) (lf 891817742196850748) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7748515307749944885286) (lf 3350935) (lf 3350935))) (node (node (lf 10920724719606218145800) (lf 7896044218846057807900) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 100949364644900102929432590) (lf 1008906378532159542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731)) (node (lf 3408249) (lf 945866977925742640) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 774708756574732316) (lf 9002893911361545863218) (lf 1138823)) (node (lf 102815948431499) (lf 9150548916650155622428) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410819158163) (lf 9298167921729048674362) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 9002812823478508863496) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286277) (lf 1008900885470511148) (lf 7748569367438147846212) (lf 1286277)) (node (lf 8929061901273685835922) (lf 8265096200508301541416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 860290892853379092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067049149) (lf 801722104780570644) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1515669) (lf 107214866546746) (lf 1515669) (lf 1515669)) (node (lf 103916399648923) (lf 1135001672419491884) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 105015977410608) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 7453331372673524531236) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 116561454579844) (lf 1080963973643681844) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 7231952432688632627242) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 981891931620196380) (lf 7674737348549831868472) (lf 4630814725)) (node (lf 33538393350181) (lf 8043555127638289121320) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 1008926169741606990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 9002857859474782650376) (lf 16577781943) (lf 16577781943))) (node (node (lf 13959807112) (lf 107214061289518) (lf 9003002008747719229510) (lf 13959807112)) (node (lf 64325255864341) (lf 783720898397323308) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241869909) (lf 105014366699556) (lf 6241869909) (lf 6241869909)) (node (lf 14093889000144529899614) (lf 7674737328758622568468) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698373275) (lf 119859854393416) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 9298167914032467279916) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 9002902910864219226148) (lf 3162407) (lf 3162407))) (node (node (lf 56628540153895) (lf 6715398554930970476572) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 138546787188788) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 1099000918584492112) (lf 16175194347) (lf 16175194347)) (node (lf 3539291) (lf 9002947950159027896362) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 92369916067880) (lf 7674728343549600366652) (lf 11208302727)) (node (lf 11142328842871013425166) (lf 819747494782468136) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14832804037) (lf 1004384089891045384) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 9002947931467330224136) (lf 16712114361) (lf 16712114361))) (node (node (lf 46731190509587) (lf 102265520603188) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512781245968597014) (lf 1080958476085526572) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 123709890978005) (lf 990896932388569124) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105473) (lf 765702099828031524) (lf 2105473) (lf 2105473))) (node (node (lf 12684861589) (lf 981901277938794580) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021021) (lf 7822239238048180518958) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 1004410481391730744) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 91266713255974) (lf 3309875) (lf 3309875))) (node (node (lf 8486322024707295297670) (lf 1008892084880834588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628107) (lf 1008926169741606964) (lf 7315628107) (lf 7315628107)) (node (lf 1990771) (lf 6272631650169745866760) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 891820483057057840) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342520455) (lf 783720904101576748) (lf 9002947960054632546364) (lf 11342520455)) (node (lf 11216124826914795126824) (lf 7822257249148155150376) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798001593970114710) (lf 1004418174752014344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 7231871355800711905300) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237139) (lf 138546787147828) (lf 1237139) (lf 1237139)) (node (lf 66524279136309) (lf 8855274919476792344620) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 990896932522786854) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 6789203550022498926628) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 1441222253529661472) (lf 981880382318821422) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16712081639) (lf 990896933999181884) (lf 16712081639) (lf 16712081639)) (node (lf 3473729) (lf 7674737338654227218470) (lf 3473729) (lf 3473729))) (node (node (lf 101716168319113) (lf 85767142047772) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965263) (lf 9150539923744552026166) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 8117315064743311228936) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 990906273405468720) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204363) (lf 89620667072540) (lf 7231970454783723536440) (lf 1204363)) (node (lf 6862972516324592599178) (lf 9298140883638609985564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 1008922871206674504) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 7453313342881852227592) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 1116999921515298860) (lf 9002956971651933814852) (lf 1171471)) (node (lf 64325255864371) (lf 8265105207707556298792) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139035) (lf 891817739512496148) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 7674674278363839266836) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378259) (lf 963877535123947578) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 8855392013067104190508) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 108864469516336) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 846766897147379748) (lf 3490077) (lf 3490077))) (node (node (lf 88255274378863047984037892) (lf 774704901304713244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 954865381221548084) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 990900782491205702) (lf 16846250155) (lf 16846250155)) (node (lf 3293523) (lf 7453331375972059414570) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1220741) (lf 1134996726765027356) (lf 9002902921859335503928) (lf 1220741)) (node (lf 11068316686594672508964) (lf 9297933724652820332584) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 64327672045589) (lf 9150548947436481200212) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 7748515291257270468616) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 8117513259410799607882) (lf 5570453523)) (node (lf 64324987297813) (lf 8264925065921484406828) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869853) (lf 1004403882979688484) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 8117504222524730900500) (lf 2105567) (lf 2105567))) (node (node (lf 33537319477269) (lf 136350381572168) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094074925) (lf 819750793317351470) (lf 4094074925) (lf 4094074925)) (node (lf 1597603) (lf 1004413779524010034) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 9002920925262728740900) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952419553314) (lf 7822203199355556839452) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107553867) (lf 136347495546932) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 1098993770618060882) (lf 16040911023) (lf 16040911023)) (node (lf 3440993) (lf 846777889042399280) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 954855490918711336) (lf 7674737350748855124028) (lf 11208417415)) (node (lf 131403384971407) (lf 954855485616848936) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416725) (lf 860280996443275272) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 9003001974662858768392) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645553156114) (lf 10939383860) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135802102669491) (lf 819749695013699628) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 1099000915631702052) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056893) (lf 7305676355290286866468) (lf 1056893) (lf 1056893))) (node (node (lf 990895282651873428) (lf 1080980471888609364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 138551150198940) (lf 837765193034842158) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927719) (lf 936853738202202168) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 7674674288259443916838) (lf 3424567) (lf 3424567))) (node (node (lf 22542605918217) (lf 6863008536317934354460) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495245659191197764) (lf 1135030259721961524) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 8255332403) (lf 6936714436824497684488) (lf 8255332403) (lf 8255332403)) (node (lf 3482023) (lf 990899676335603760) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885804043) (lf 94562496708652) (lf 9003002003250161090620) (lf 2885804043)) (node (lf 63225878470707) (lf 954855485617012776) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040023) (lf 1099000913752653832) (lf 2040023) (lf 2040023)) (node (lf 70926889558125) (lf 765693307761541140) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 107214598111286) (lf 12282159251) (lf 12282159251)) (node (lf 8120639541) (lf 954857684640268332) (lf 8120639541) (lf 8120639541)) (node (lf 1827035) (lf 105014769352746) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7674647265562168016932) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 1135030264486920288) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 1135002771931119662) (lf 581699) (lf 581699)) (node (lf 16175112361) (lf 1099000917242314812) (lf 16175112361) (lf 16175112361)) (node (lf 3293509) (lf 8117504232420335550502) (lf 3293509) (lf 3293509))) (node (node (lf 828755251310133384) (lf 1080949679992668188) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223433) (lf 9150566945342316298294) (lf 6510223433) (lf 6510223433)) (node (lf 66528305913909) (lf 7231889363602151653384) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391869) (lf 1098993765584617520) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p29458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18760cb861c85d70da417542ef86d20bba178c36905e1108e1c58422865b0d9c196432786ce0c9a192c367064907560c981d483af064c0eb4225832a0892147c197051d0a4e0cb829288570e2c2154425871610920e7c193039d11de280847685d30da417442ed86d20bb214bc197052d0a460cb8290852b065c14a4227832a089a1d8c38707610ebe1c383ae87570e1c1d543ad870e0eb21e5c38907950f361c483cc88530e2c21444ab89fe12aa253c4ff094d129627f84a4895313fc254451589fa14528d5c3872361461618291aaa2ef0e2c8bb5167832a459a29fc53f230946fe2ac9146a2bb06448ae5113832e444a87dc36921f50e660218398a1df064c877439b808e0e6a8dec5510c2946ee05b91b980b6074a133c1cf03aa15bc133415182a2060239ec7f30e7946de1018ba88f5b1f143d6475f8fe61d7a8dad18717b939f630383930efe1fa273bce771cf946ce38987e884c31b541308180a363018c2ba83b0a35f02b4055802887270df41c951ad8a6200740e951ab86d218bc07d82ec9edf13d437585089cf70cd48d544278716109a73bce771cf611047b74e77887210d473b51ab898e461a8d4c36b015243ca8d3c1910ad606ac00781d4a34b060c19a8121028d468e21c909ca34304d48cfc0a503011ea637184f90926103c3d787b1101620043dd87a90a12058c235519d8dc6131c8c781850f8e051c390c77d0e41461e0c3918689270494332840f0925466e33683268a1b13d428651998a0213f424451978ad6162a8cac5b90b6e15028c9c36901f60ba28c8c7bf0fe31fcc3f8518f89ea06142638508a31b3b1c851843721953e1635d86c30d3d1c561be803501c21c541c944278be6109a7bac6ef0d4139f673e8f85086e3dd28c5ccb11b8210dc6cc507b9d5241ec21b905c9fff3f8c74584371ffd109e0688426a3131bbc88b91750a81461e27a86eb0a1244841bb51858a6200740ea432986ce0ca28c1c16f023546060bd811aa2ff046c0b7815ea2fb45d48bc517b852e00a410d8133065545e602b81d4a2ef13fc2808422a2eb15cc2b786d4a2e7084c1934283831e0a0a8b8c38b018e109a8b7c66d0651445e3779116a2db0e2c213470b8f721c2a7fdc0fb05dd3fce1c38569075d3fae7f58ff307ca3fea8b5d08d212a0f9484d41d1832615ac0e8432b86ce0caa8b4c3670cda0caa8b3c5a1012208928b2c6d90bfa1a3a134c36b04d145565f08bd922aa2f928b1c6db0d1d45860c680830421457e0c88247035d1dfe3dc877ea2bb156c02481aca2b702f401982bf087243dc388c71101c11c4e3dc8712835f01040d751598d3a397e22c86168e2b1e043b787149c83396472f84351c81455e06d8146a2ab1b6c33085a5097a1a442e587ff10021f6a8a9c6df06e94546003872aa29f1554796514d8cce1bb436a514b8ca2196e32d86d4a293020c10747518ff21d428a3c191008a06b28a2d1450a9a152485251459e5a15147975143a28642642a590c8a28715142a3909aa283034421541ab8aaa06aa89fc38700ba0ec289ec02921ca0a2c176513b81120f2289cc501020a00a409381808e8f202c3a3513789ea142c0a291358f7a1c6640087188f071e0c3c846678cd2199c2a05133815202da898ceef1ea6077c70641ab832206aa0e9c19303a544be04483caa25b3fe41ea8feca25716741e583c7004219bc2a0512983be3d0a726ce3d1caa0f5472651278cd61384352512582461252891c4f5030e0de428591218ef21f0e3e287c2a23f0be41bcc18706f1447601f80c10051446e3328125062144661b38675222f16dc36a511589fe0d9c33b86d4a22717cc0688292a2230aac22080bb01c50ea62b180510751443e0ef910d833e442e03691098e5a1c1e3fd8706a20f16ec2ea51058cda1b52881c6ef0d3d4406341843f0c1143fe18c81808fa31fac3e850fd8d0a182287dc639020e0bb287cc5f10cee0a5287bc54d057e068a87ac0e30e231cc43eb87108c97192c32986d4a1e716ec13441a98aaa06a2878c64f0cb21b52876c38921d943be2b581f305c2017c0ea50ed8b4202441e540c1818603040c046a986d6099a353c6a70d721aa286ec19721b91cee87181808e071c0c39d47858f721e123c1c80b0fb11bf637e87828f1f03ec0c0473f8fbe1e3a1cdc3850735001e3fc873e8007001c0018595041d1d4e07e818088bb0e1422e83968e731ce43fd8752a1d71fec39c44658aa2154c797439b8aae0e6a1ccc3850aa60e621cdc4650735098e1b582628e831ce43fd8740a1d30e141cd47378ff21cda3aac38507311d0e3aa87eb0e85439e0c881ae889f031c22780f0820b04040828028a1cb040c07f8028a1c703e407b8028a1c319ac09684a68c3b0314149407b80ee01ec01446178c3a149c30b50df85fe0bd417e8a72a1bb03142f48292a04704ac094900ca01f403c811900b054a4132811c2b10532406a807d00f20460a7c83b419f8312067a86dc1930a5e0a240eb50d79dee435c86d8f210536404277bcef705620a641568f02a1b70a7c15a8ef8a1b33ba41548fbaa0ff0e241c2905d20de0f4c83f50d79dee435a806c0c5005214ec14a4ef7a01a0a9415d8ef6a01b3c44150900ca1af3c1480382a9204d4356200840307ee3062869c05b00be0602868c03f01e13b5e11a823b047a3b5a867c18706e9) (ReplayFast.packedGroup 6 0x46d2900d1c517ba2f944ed836506be133419791c517ba29a48e69186a3fb015c0e9512b8dba13242d5912b074947162e786f702d247dc8e2840923f947162e786f7238a29a28fecbb514d247f4706848300f22f2c8ffc397071e3f6a8fec19900ce44cc89880b7014e47ee2b581d2a3f3139428a51f7976a0fcc5df51f597b2477e09684a88df3198424a45cf8b9e1b5c5f08a69065e477c5ee84030df209d48f389db030e0d641bb8ad923e71ddc2d387dd23e33bd42e551df94d22f842e786f104ea2f948f891df0a22120c5e584cf1fed477e13a832f23bd47c68e98be0a3df1e2c40251d388022ed2880d1010b95455609b86770951173e5f08a69065e2ed42e7827522aa276c8f28bdd09ca477c28a515594d22f8413a8bb508020cbc37491ed0eee1f748e94ef58b622efa2e7ca6917c22ed42008be50db6169413a85cf0fc21f0c77a8bdd222f13242824ef5976a29a45f0840117ca09d42d286db0b9e1f6c3eb87e30ef647bc4ed832f222e1a443598ef522a947be5f0832f23db060c80051eba3ba47a63bc87c30a19479e19791a1830a132c8ed50018dd20dda77ac4db20011d162f18540847f061c37583770ee61d1411f4169865e3bd40b48a6906b22b6413891a117ba2ed48f2c18723c71bac1bb87790f860ffc28651e181521aa28d0c4e50a2a468413891df8dd20fc45da8bbf23aa16c43f087e30f321dec1bb816507de0e7c23e8bd2a3bb1bac1bb51d78c221a7a0b4c9db02d22f7426589db02d22f740c2832f23ae2ed41ff91daa39302a48e451db8dd60ddc8ecd1210749475e53491b51dea276c0b48bdd176a0ffc0c2832f06aa2ea437581211cc5471e3de8719029146d61388ad8a29315442c54e63829244d41d2416993b605a43c4c48323691e1e2d8839f07dd05a61978bb51cc61454241847d07e210245e58bd317c22efc1c785b1073e0eec3c387890f221c641f7816502d20522731cef509c62f2c34e8a69238a4524731515b8ef61f8a8a4ca69238a2ed48ad9148a38b09d45f08409220e09b45a651b589a22f2a8c4c03b223d44068e7850c9deb3bd45f291011dea2f9488bc483222d45ee08781809deb3bd4534832f01362b6413891b514d23bd404d8ad904e245ec03c81ab02ba3bc28bdcef514d22ed404d8ad904e2471a77acbe513b646244ed8bb517ca0d941af86df03060cbc53491cd06ee1de43e1917b17ba0cbc53491cd06ee1ddc3ee91c523aa145424191591796398e8ad84831bb23bd408a80791cc611041cb8eeaa3ab0fc42048be123a72efc8e8c5b10b99471603382472389473e3e187e0a39b09d41368be1169a472e0548213239316ec35451c7a2b6471677891491bb1470e13a91a188122f828c4c4cd09a62f742418bcaa2fb16d412b517b87fe0e928b9c5690b15456e12381a8a293019c23e850f1dde02dc1db80a7075a3bb289ec553072944de3df87ab08d544ae34891258fae1ef288fc5550359014e02980550301445e2678bca8df71bec392511182da1f2273ec54b1cf91ee633087b8a21f00ec0d5510189922f7287bceeb0a963bd2811c4351d0540363b183109ff703442f982949023064c8c4480f832e45ea130c36b04c120361b4913c84cf064c13347a98c4a1ea2405c3691ff520260c9917c9003061489b47ff805e443a284c6e30a111fee2a291008ff3065c81147f3832e40323f5c4ff2341124e27b84928cd319a488b47e786d645ca3efc18922b51f162cb91488f7313dc89247b5806643da3bec6eb223d142e1c4912a850300d4888418f831e0a020cdc189033508360c6820c84230634108420f831a083a1d2c4f50a150dfe1bf83a48387062c0e141bf831606fa0e0c18b038106f60c581bc834306240d0419d831206720d1c18903450a160c78284874f0dfc1d3449189ee124224ac4f709290fb627d83ec8e471df4391477b8efa1dea3b5c77d0ed505b63e2816c8f4b1f143d2471f8f8a1c7a3ccc7c50f311e2e3e287b48edf1f143c5400d8ede003239ac76f0e691c363b7870c8df71ee437d479f8f721e7a3eec7df0fb91e5e3ef87968f471fcc3d1475b8fe61d6a3d5c7f30f551f5e40087fe8f6320043d847a190021e823c6c8010f191d9640087648eb320043ac474590021d12394c80b0e511bfe40586fe8f5f202c3d747a790161e9a3c8c80b0f211d8e40587628ebb202c3ae47cd8fae1f9a3b6c7d70ed91e6e3f5879a8e9f1fac3a7474d8ff61d32290c7f90a41125e3fc84968f3b1fe43ce46b790221ada3e5c80d0d6d1f2640786b68e53202435b45218f921482393c7cd0a411c963e5852082db1c9c0b647238e5205b2380c72502d91bfe391816c801b1c0400646fb8dfe003224bc6fb001911b627b849688d713e4235441189f211b21f5c4fb07d50fa627d83e887df13ec1f74383870610428e0c4f50a11141627a85048a0f13d42834f6f830e3dba8d3c1f1234d466e1b3919aa2f3064c8bc516f86ce45ba8a7c553229d06be0c881ae86f31bac1bc51618b2e458289dc389227545062f99140a1f3065c87c41a9832206a2897c389225d0ea61bf83a8a1e70dac87951b180861d52870c4e121c111962aa846488bb011c22e426586d609920d6c1910359087e0ca821e844706541114221832a0882251c4ff09450e5e1c28396872b0e141ca43c987120f221e3c389078d)) (q (ReplayFast.packedGroup 6 0x12b425f84128eef2f8437491dd177e46dc3bb878924b546de0518be10dd216c40b48ad90b4e492c2e58be50fc21f643cc8747236d1dde2d887770fba17323c4d1dd177e028c5f086e90b6247b48f9833517ca2ea43c487910fb21732930c137030147765f091dd04e62b6492d91dd17c209bc5a6827315b209d45348bdd030e1b9c26583a50f7a1c6492e525f842645a292ec0a902d223cc47891f524af2ea490782130d8a098c19581c723e304bc90b42d98402048416c51dd97ba061c5f08bdd24ae276c373816924ba2b642d3924b17ca47c40b488f311e21f843f187c30ef60e948ee84b106662f64049809701622ea427f812d21c219ac1b3818106524394889525d97c22f7492b925b8136276a92cc127025200a292bc6e709960e948ed87c1066a0d143ee8ba915b21b9c92b8b4d241e16bc2e652578dce16cc2e642d9867a0b623c9c7b10f2549563ec85caa4a704ac8b4524982d21324258924917c9494687290dca49f1aec36186a4a36f16d491d8789236d49365f08ad902d213945f285a724970d1c7e95249a24e2f62923c66d0d4949161018f8aa4870efc920c5b507d948fe2f686d4a47716d412a5235808a439a903c213241a05c48b451f582420cd40a451f386921b7c1bb51d3808a046a2e7c4cd0dba0e92209c6a50cd62f621f0c12105b3198c189416985b2104c0b483f102ba0f849038169882647d48f9816907c32f7411fc6f70a2905a68fa82d9082605a4197923515b20f845f283570dde2ea48958b4d04d6080c2e7823ea25702a48e980b687c348d456c81870dd647cc16c832f0cf644ac26485ab06ba197c33083a502562f643de84a90f1a0ef41f05237871e423a8fac41302d20b64197840917ba2ed45df923717ca0d5c1ac91e517522b641358b4d06d616ec05490f30d520714100916702ba48fc91d865f0cca47d291fc41308122f7491ec1870dd6143291dcb99065e1efc3dd87ab0ec64844189923997a604743a9c5010ea548de209840917ba061c16c832f0cf613248ed923515b20d74895826b0256197c3308b4d17b216ec05486a921da0574254523581360b62919c7d70ee548c63d9873f07bd489607580e70051474e0fa90f288272f848e982d917c248942094ef58f561042209c2d908262f8419786e91dea0d6456c85a7177e16c49184ef597c21ba4209832f17ca169477a92318b961f843f187990ef640040b2922f88fa2f4c5da8787177d3bd677a8be0a3e7057416c448d891a2f62209cbe105b20cbc5ee86e7082648bc1ac8ad9030e09cc8f99000a45f2f945ee8be105b20cbc264818723b648961399204a3cf1f0c28247898cda48ba16cd1f705b2479c5ee86f1176a05a43c48be10812145427184d90baa2f2c5ec857f0b6e0e3c1ca912f244a2efa3c4c78915b2169c4ed832f177e16c413986e9240148a609084ad09b205245ec87170f5e48628f3d20713b606143c48ad905b205a4197922917c21bbc1ad86eb0996479c1d2826b0f7e1ef43e38b4d0f561c643bd85bb029a052486780d502ce048c1798bd900fa046c88a80fd0c3e2f4c2088bb5073e2efa914c78915b209cc91445bd84c609a42de8224a45f0fb41de83bf17b213648e2522d829248ae38c87bd0a0d48a68f389da9cc71cd43c0478985b205a43c486ef1cc62f7420485150baa02645da84e309b215fc2db90e923ee2f2c5ec83c7177e489e1c79225877e423a731d1f71cc5488e0bb811aa43f120c30c52198cca0efc24a4e6385b20d545d489db09961bac73189da8f13276c90c8bdd0f1248645ee89db05b213f45f086e906aa2ea4090816911e623c490f826f169a02a41b58183065e01f404c8095048a052487182630e32071c3b9921706ea0304910c2f30235487e5d4812103060cbc8f6921d8ef21c7c0a4521997c2104c5f082d906aa2ea44ed84cb2431486e05183eea4331ba4731c12103060cbc73142d985b20d92904c6770955104e2028bb485b348245ee920724120b645f0835f2396104c5a65217813202540144413976a2efc4ed8be517ba13340c286dd074a1eec3c885b501460fb41f783bd077e0e7c5ec8bd30cee04dc25584a9082613ca908c39f0c5203d420842d993b62f9490482d917b9480e07d82ec85b3133436e818502d20cbc20185a5074a1efc3de875f0fae1a44358865f0cc2198c5ec8ba909fe04dc1b39211169a084c054832d04c609e40d881c51732480c16c520986ca48240b488f311e20d7c37b8409242d484e3389212a42f175436285b70b7215fc2a08099012a0914909807b0052485605380b6a42704bc146832ca42316cc1379200a41f02a4906c2130d5148265f0836517ca47dc4ed9209177e169436d8169065e16c4900826f24172d3403e9132a4132f944ed91f706be169436d8169065e2efc2d891ef17b219dc09b920104de2d34054821304c60cb428781c52226129a900d1ed22b6172a8f7c5a50db613540918661077e1a448f78494a38b04dc25448078e42201a2e7cff9220e175411985b704423e420b4d209240247145ee8a69065e05a44ed835915b21bac0c3827123d505a690485cf24021bbc0b491c517ba29a4197818509961bac8ed83a503ce1f1c3bd90cea41347145ee920787fe2ed2901c0f30301480690091c517ba2f94534832f2405481604d8ad8a40713248c391b58136) (ReplayFast.packedGroup 6 0x47023b4c1850ed147360838476a38b189432140cb819e032c0c04a1f8992132c2588a1ea387132426584c3142146de0078017013946d61b3812b030144ae095832a989b1ae42ea4ad981ea2b62605cbb521ad0f6e1ed83f10826302c62684011855302e20183ff185d301e043822287b71bbc1f8912b0136104c2ea85790afe1b142db83db180e0d5c095916f22721a840cb85e90446008c2a04c07982a302c1fc8c06a2730d5c92943db87e2104c377912b236a026c89c826b0baa16dc2bf830b0442080c1998f8b1f2646c41ed83d902ba3f7a8dacb8716e20fe45be5139966a2c241fc8b14a25b04ac8b75123a2de43e62f486189f93048c25d91568ed3048433284b506261da40a4458f8e5249522c6c58d0a46163a3b0c12b24bd05b607a862902da1d8416a4fc5815a07341344ef581d203bc01441c3809a070a5f2c0ed02bd2f862cf822497bb061420185ce97b31b0c87c82ec97971e5c3e04bbf84f6446a5dac0c5051d2ea68e091250d1d2d361c5838909492b6631482d494d3180406d8ec693b73bd43ca48f382620602478c0db02991da638f87688e8b071413282630d9605dc177411fa3ee047a2d4c5a903fd1cee0aa873a843705c405b4169807a0e5a08fc21b023e05a48da8a6901362b64135920a869f061c8ed4169823e086c0b488f311e2349c6928fd1069e2b641a3833317ca2ea4095866d065245a404980970e8a088c05480b70302014c0648028869f026c08fc21b069e047c56c826b04e209cc5a68a6922562f8208fc169023e0d3c4ed821b11e623c404c809517ba2f8412a86ef169a175413686c50b6e16e45348f75177e0f2c2bf8bb50eaa150430585e917960e3c82b908f066a0efc5d48bd9026e0ca25eed139069f0d3c08f821b01323f145ee86f10a2a138c5e5821b23fe2ed27e2cfc5012a026408f89db02d20cd45d4866d0436349469388f311e2132c37591231fee0bcc8718fc9016e046c22d817121a203141944fc9812a026487180af00ea47c40c0480da25a3f6a1a7c34f15b11056111821f0b4247121a7c9db043605a41a28fd0823f276c10d816917ca047c56c834f0b5641d208fc9db17ca0d244ed8be51f92086c0b491b717c2047c5ee86f70132025420a90748b5302dc053857903ae1504319880c882b086c0b491070baa2d342db826d079629a4834857f07aa1d5482b411f93b62f948db8be10dbe05a410d84d520e608a47e4818311e623c428183a509e613bc3de842d09161c640a4814d23ea047408f8ba9239a19dc534832b0486086478c9075006616a42bf85790346150439585d7082a1e741c19070a36f3f2489cc21b04ea09bc9058a689f93086c0b483491fa13f1610d81691fa12f4e3d587be97331ec43de47e1a43a0dda3ecce6307251d1629281af1ff208f477744138de247e212ac6ef220d086e47988f1082610245ee8bb5177e086c375818704aa2b641358271169a29a41b580a921e6071c0e28b990e8a276c049809722722f4c3bbd2110f4e1d2e3dd850c8e8b104c10d825515b209ac5a680a921e609c453481c517320dac2048bdd030e1bac5df8bb509960d141d287bf0f7a1eac38c92112472052212ac09b04a9123607e847684ab104c2048bdd02d2061c3758bbf11e623c44ed84cb074a1eec3b187af04aa2d341b585bb0152472c87986a91752080410a8121066a48641898bd90cbe198c27f8be50dde3dd436a91750aa21d1212ac41308122f74375818713b6132c1d287bd0e321eec3c88bbf176a23cc47885b50146490c1f78bd9073e13fc5e980b1013202548fa810517520d9c930421b882610245ee8187082610245ee81690dd623cc478877715b21f644ed87e1068e0ccc5f28ba9025645bc336916921da095410d80a921e61d2c5348097236e2e64184911305f212ac7e49123091a3f128dbc1cd050e00a23a5c41302d21ddc12a80a921e616ec56c840917ba1f644ed87e1068e2f941998ba9025645a4876866d22de0d9c3778bbf0392071488984ab17b20efc69181810daa03f42f6863a84ab05a456c841308122f743ec89db0fc20d1c5f28333175204ac8b482010dde1bac5df8b4d0b6a028c12a874b24921f0c1d247e188262ed420491e517b91f66265834523b51dde3bb925a8f1315542c54777882610245ee81690dd62efc26583a523b61eec1a483350e8e1e445f28ba923962d34051924324762f64100813722d1104e5f0877704e62b6404d89db03062f843bb826f169a02a41398ad923ba470c5348bbf02d223cc478925713b62f841378b4d015209cc56c86e9066a1e243ec8be50de248a40b4841320f91f6619a866309aa1a44403925c8f132f840b485a517ca1bc491486a50d4e1b142a88269039216123bbcbe10dd22efc2d887770306276c3c487910fb2172c2d392048f1305945f0922f23b91dde5f086e923ba2efc2d884fd02d223cc4788777169a0dac054878915b2169c92585cb17ca1f8c378877b20020d1419989db17524934095866d03020ca40af8093012e49443514789a4b61ddc5a68be10dd247743c491d50fc61dec80083351752483c2df858c8f131ddc5a68be10dd247745df85b102d21e242e592010fc20cd41a4871f17522f9492e8213097e45a409b8bd88f1305a42d28be50de2104c92e87190ee6400419a8ba90cda143c352441382d2))) (q (q (ReplayFast.packedGroup 6 0xafc93f81a098ab324c944811918a94a2664580370592013465692878472367e6cf819ea50b0d9c1b48558a5070b240ef81db18c2046468a5277a4c649dc64d528183b6346a93fc439017a1c4293ec04d00d143f621c85d921f949de68d82791966362c93b82290fbe49e613c925ea4ef156c683822b0fbe497a931c36706d22ed2105c1bb041614828e9c1a103b6077468a510d86ce0dac92a50dd8ab236fa6dacc7d016a36d2678c24d1a3531ee11c823319fd31e605e80e08f0b0ad415f8c9285930b241b4836b073207440f881f5221a31e43c28c7b19e2368601b803118b133c61b4836b0ad6075c00c800f03a207c46788cb719ba36841b68cc09a3f335c1ee8cd899e30da41b5856b03ae00640078cf1055a0a6c9318d371b423532678c54f06d20dac2b581d7009607440ec81f519e20684399870b21ba347c63083b500dd43762a7836906d607440ec81a10e661c2c1b4836b0ad6075c02581d103b201a41b4836b0ad6075c00c800f03a207d463e8da106da31aa6d0c45f02ae03c263dc78518f244341b4836b0ad6075c02581d103b207d40f88cc518de346c6cb802f21ba34ec14d8c7b0336367e8e9873298f708a411582211a0d31e61b4836b03a207cc0fa8c85221a0da41b5856b03ae07440ec81f503e231e4662854d18de00bc15a81a10e661c2c025806898f30da41b5856b03ae012c0e881d903ea07c4678927918f610ec66b8c7924ee367a63dc54b18f63684884527b99820db465b4da1876a367c1ee8da098f731e41ee8c7aa4f30da41b5856b03ae0064007815908b603c28e9c70b00d144260189108a21b0da41b5856b03ae012c0e881d903e607d40f88cf1197a34546aa8c671ab2153c01b83b5221a08a411582211a051e161b4836b03a207cc0fa8c848e4b1e143924cefa3a6439a110c36706d20dac1108cef043d49de1da922ea4eb02ec0705273806607ac914526f8a6a1852884d10907251f663ec81a0a4c70d9c1b4836b05220a3c297801903ad497e1b383691b2e156469d5255810e089a910c36706d631760448c5ca2131e04386806e99f71c4c0714cf9892e1cac0d04cf78f5a104267ad109033d33c61b4836b0aea018c0eb4cef8a5a005c0eb4ceb84920272674c499078d339638881a288c3155c230839499670d9c1b4829781a217cc14b403d8aa600f22adc36706d6499a024c0490ab643a252fc2fb073703848d9860685930e6c52f8cb3059207e40fd8ce902f24882671c15d0d3d32160bc811a8ab317a4148439b99f215641cd8cfb06d20d9c5da8ce50d921b046428ceb0d420a9434289dd19c30cd45d54c858ab20d9c52f8cb3048e0d6a2acc39b06d20d9c5da8ce514be32cc02286c90d820dac2ac90e70a4a088467c8ce1190a056c34f835c8ab333e41b48367176a33941cd855919c20b2452f8cb3034a457c642ccfb0d920d9c3608ceb0d420a94342830d1755156652f8cb3059209046718ceb06da07e4674439b99f2297c6598559073633bc1ee83d519ee33c423186550c3214d48974c5d8b42089a52fd25519ca297c1538c850536497a52fc2c924c607f462e802f19ea33bc2a98117190a297c93787330e2603842168394a4e30024034526fa4c60b240fe8c5d005e07640d0854919f133d693182c903fa317401781d90a9e068439987130cba045c6428a5f01c210dc216844119ea33ec2f3926d8aa21862935c15921a149a64e5833713b9499e043821ea2bb00cc8ae5263859205e4931926580fa046a931c2c9033204540ff5257968609bc5d95255859207641b3836905220a3c8898bb50bd202e467a8c8519f610e415f80330a9a457638881a0a26f1f3439842c9a2ba32cc93183690592295c1b59136a2bb0b241b4836b24ae4974672915d19de0b2467d9265190a297c01a844124aa176c3abc2830eae498638980e0a4bb0d9c1b48291051e149c00881aca4ab49541558ce4a4af497452b9137a4ae2cfa01ec03d0ea9297e1b38369017202ec1478ce485930b2432e92668593499c0bc8485059233bc165c55321d205a4023811a85934984674926724d6121452f848708fe33ec9348cb306ce0da42208435087632145da811519ca317416482cb03d6298489b8a6494bf0be452f526b8caa499a89bd1371edd49a6933865d24ca05e42aa81ad0076046a933d26106d2047c18482fb19d14996022911ea4c74954672836924c5498692a8ce506d24984659926385360aa4674925b19f5498692a8ce524ba33ec155829f190a497e08b8ce8a4bb49546728369237e321414e8ce924b7195c184525784da338a92ac36706d20a441478bb50a4e17a40088c85035a33ec15f8cb2a4a70da41b581cf80ae073a928c34322a5493633187289cc7398c0cf441f8a5e0ebc20f4265832a064c132441f883e11da91fc40f077e12dc85f45f18be248fa348c6630d21492e74f904d057e3c32924c6f708121452920c6250c7d48ee8c88648a473028c920522f805e07ac2a682b5245301bc907d1090341482e09b8677094d2ea636e8ba8a40b02940538028825304a4093920180f201d401451ff8242198c18851f986aa45a28fbc63705e147ce25883bf07ea42ea8f8c62901ea0b5a8f2c4cd0291477678f8e3503d23f4a8edd1b501391d963b287caa24b4494349511d810e065488e51d5830a048c25a91c7a38e) (ReplayFast.packedGroup 6 0x68c0cf829b03b2496c64945df8466153c01b837d04a20d4415385dd834606ee0dd872a86a30f746a4425186ce057434e835e8423057434e84f109e6122c24c8211017a082c2878d408423143c6d8420b8bc20e0a06ec4550a8a037469b8d6d192e0df401b854f054e063c3958d7904160f546b9922103763412105cc97086e35d421e8d771af20f543cf8d7283770b240c5836706d20dac5c78b9f168e09fc105418f859206840ed8d1681bb11542a280dd1936151469d82a105920d9c1b5818f1a0e0c346788b40831f02ec01982a10d921b04910910d1b06364c2c885250a6a0e042a487d30e561cd43a881bb0cf61a8432a818e83770b240c5836b0c36365c2ed86850e4e0a0c0dd8b4e831f00cc1508c510a9208f43e9872b0e621cbc00387510eda1f440c78d07221a164429685ad0b8616120c7c0bb05920c342ca820d04220a141a8818f0b5a094c12880810bba177c374813f059a44423e9c2c90342068c0ed82290462156c67f4683849a322a06ec36701ba1a0c64782a1173e0c343e946838a9e00dc1b382b9173e0ccc19a81a30e661c4c07240dd81ba323c21b84411a8a35342f386831a66195c9364683991e0ae42a78037059207740d087330e16352c1c783d91a8202d4632804d00dd03762a7803705920d9c1b482a10d061f4c05d8437088210f43f282c703ba2e2c0d083350e661c4c06e47e58fd20f546e38d671b76343c2f386570fca44323f4c7e9244244346d78d5d0a4a14d432b86188fd334446858d031a1a34242f38ce90cae1f9629286188fa732243c2d22119460f54656468385420c341b3838f1739180e3bd87f688ab151465c84550c06320466082a3198a0b241b3836b0d0632d418687848c0715146628603022e32f23c2c8f716811a0e9108ccb07aa336222ac545198a32e43018cbd08aa334c2f0868306ce336408b8c810f0a1fa41af478599b2151c33d87e519ba0aac3c2860888ab1b241b386c10fa6320401f8157018e0d7c078845508a61a7a3e9c6830fa51f961b387e48fd305741ee8cd68fa70d9c3e98cdd0fcb1f941af815d1a3d1f9634e8d1e8fa70aac2ed8cd90f0a1fec66b83d519961e7e044849907911e1601a80bb24c21fa2341c78519a610b41b3868319ae05741af869d19ba110464080c721a11e1621b81171901180e1b386030f0a49ec3cf8cd3086e32040ab835e8f3f49ec3c283670d060d7c0ae8cd68f0b49ec65c878519a60b24163836706d20dac3418cd70d3a057466e835b053e091459f88f719691a0e21e8c81007e1a0a3c2c435085e337434e8cd68eaf0d9c1b48b8b066a2722341c157089d181605d80350ead180e65c86051902180c16482c706ce0da41b58299053e330466e815706be0d6c1228cb5196e09345ab82ff0c1e2d72301c60305920b1c66782f3059206c41b480b5196e07fc0f08a568c0b035417981790c0a02d408d451f837e147c1414605999e180e1ec8cd88a8b1e142a286051966334c662836706d20dac1478bb5052202e400f8c810a5e175c29a85270bd2089c66e8cb50fca1e7c1af835d02ba180c66b868319b11e7e66e8cd3198a320436483670d8219ec3018ce306b5180e21b822919b216543cf87d30fd216b430185c30c7a16123cfc4370f3e0e0c24583d5078e332a3f2c3670a6a0dac1138cb519ba334c6628c81086e0b2466082bd0fca23de1268cb68fcb0d9c1b58b471682119c19b8335169e139c4da460586ce0da4942829124ba149c302915f1afa34bc1b681f91ad118161b383690522149c8af9263250a31541b483670522149c29a836b051e007c1138c7919f6175c05c854519661b2436086a10c0a341c6858c751a09181615b82c90b2a18143428d6d0fca093468b47e5888200d415b836906d6297c59f46058592062c1b4836b169e2e6c47b81bb05f614843f2860499f70b2436486c106d632248af86a1192e322c1588d2898f349749318c7903f2324a63cc36706d20a3c14885270a6a0dac00f82270172497462a92850a8a32cc16486c90d8231e4683915f0d4235b467d8d1a9a531a141268b4e98f30b2436486c106d6457c3508c791a5235d46858cfb849a0af43428b4e98f31b2436086a118ea07e46a84c75888200d41b382bd0d0a43f45d587e9066a33ea62acc551ace0d9c1b482910a4e457c6bc836d1a5931560fc925c8ab31cdc0e045458ab2152c2a28d928ab30d9c1b492790a8e15646e3478584f21e142a7854d24bd1e1693b803724c632cc164836718aa0bcc0ee8c75194e4a146578785086a17640d087310e5e322c3e6874f0c1219ec63c8db506c208a41228c89195a09342d282769b6b0b24364817306d6026c0ae855b094e32ac64484bd049a08ac55e4d6386ce0d7404d835e98f30db464b4c75859231540ee9277006e32cc1b383690566068439987310e261c2c3e6927d18ea31e421b90dc98f30b2401b81dd05660684399870b24fa1cbc3a7877f07260b240ee9283059214d42f4910d1b6a34bc6888401049a08ac13b4c75996611046b18c7918e9358e22092830bae181c31e8d62a5070d9c1b482909ac702d436986c100fa17542c64c55a4ee498c941803719660b2462a8d63250e0afc0d087330e164a2493e8c74a50f4a1401b82c918fa013469792871b8d358e62a803719660d9c1b481191ac64a242ac8d68a513)) (q (ReplayFast.packedGroup 6 0x195c8cc439588ae0e52341c69d09d919fe33d84ee8cfb1fc4323460f8a0213fc24b460781c246cc30445e788be1a7a2efc4ff227517768e785cc8b2f19943b28bbe8b23058c286451f830e1bac33084b306864944919868e8a3733d403944258a0213fc21244998bce45da212c0c70849125e1c59140889b19dc09b832a87c313d426285fb0a120d468c88642859f1bbc882428186060bba13fc051038109f613e82a90556372213ecdcb057e376a128c30b06bd084633584a28417143c2054209809e01a2102c111030106fe274812d09e506ee09684aa837319b435041a3811e0244195418f8c72473209fc037034504f610b81330649037601f80f10143007c04e4083a1d61cb2004c4550a8a002406e8083014204f409f82a1054e325a09fc13d0a9e00dc216813f192e063c05d872b0e661e7438980e3085a113422c8d75041635da09fc13d0a9e00dc21687d30e661c4c93a82c906ce0dac0df413d8a9e00dc6478d3705721f4c399871306a205041f040a18a9e00dc10880a11a6e1f4c39987131a6e323c21680e101ca323c05e8d45028209fa050c54f006e10b4164836706d606ec6578d7d18a602ec3e987330e261dfc07183930276050409f813d0eae3714166833516820d240dc8bab0142138c3918ba50f8e0ffc28341bb85920d9c1b581bb192e06fe3c28c89061a1a0c5a041bb8a9e00dc05d81bb0e22063a0ddc0bb0bb6153c01b87d30e561ccc39887510e261f341428281067a1822041c0dd001211542a281bb010608441978037085a0d9c0db82cf0e661c4c0df84ad02ba0d7c27184dd040a082413e8cac84130b241ec8209058e09f4649420985920d9c1b4836b1716272459f8b9517260d3c1268768840b0b240d8836b1a0234cc6a58d1303ba0f641268a411a8202d40ff41bf8d920d9c36082050d3e0d7c09d820901c5020e0418251037d020e04182510409020e16780831a960f741f0c4591a910d4621680e3017a11346a242cf8a9e00dc8e982c8810702ec01b8082841712fc10541bb88aa03740048545036e0bcc2a7803706fa10b4164818b037608441678c8f189e32246568caf046616542ed81a30e561cc429087cd0ac2157c30486070cfa19fc39487ed0c8d0b3e0dd8211036e10b4167854f006e0d441f0827d03450f860db87e51a1d0d460db854f006e09f463d81a2859f084401b82c9031634046a58d4d04661ed493f8d4507ba09fe2258d488423177c64782bf1a9906ee12881bb037f06fc65682a71a9506fe10282a706a106ee2a78037037e1ccc38982050376082605d83511a9508161028caa837f0d9c1b481a3034208a40ec835d0c1e0c220ddc42d01c10376004842d08aa151469d8c9b00660a9c05d80dd036e341c0dd8d930466339206ecd3b19360a9c0198d6d01ba1f4c0ddc5491b25037669d8c9b01760a9c0198083885a1c42004c4550a8a0b2406e80831a76326c0db8033054e02ec6838009037e33c40dd42078a9a176c0d082830ea21caa0dfd281059106ee0dd872b0342146c28b82830e7206fa0ddc7370ea2147a004c455040e06dc68385451a760a9c0198c510592062c1b3836906d60b1c1678d55037600246cb8657114a2d04184811f061e09fc0ec86e51b26190c2a485950fda0684394872b0abe1482004c2c9036e341c0c58439087e362c6c7815d041208a43da8d931a361cac2ca81db000e1cdc3e2820f1b0600246748499038214d4211856308de3602104c36706b5081e0dd85451a760a9c1b58b46837706dc6838cf10591020e06e84550a8a020a0dac65722b1020e0da8083191e10f42208d4904a23532041c1b5010610f421d842f195e08246534083836a06ec10384370882020c6e28db9041315442f386550c31020e220843701760a9c0dd854f006e0df4164818b0412068439582511b7e084408c8c7d009a125c041879f1b5d0846164836906d635a41638b3f049a34ba104c2c903b609446974207859232ac1288caf040e076c6454207886a329c16482070aba158c64f846f0755081e2a7803706fa0b240c585db055210d40d08ca70e5614842c8859719d2328a102c3dd1959080e0c187e0837706dc644843d088234341288d10836b06dc0da8c89036e340415381bb06d62d1c567826b19fd06ee0db8d0101760a9c2a78037065e0b2411481a31a1e1cac39987310ea21e7438987cd01c60f541ee83d91a1234340dd82111a2106ee2ed8283050a182430382c7059e0f8433f86470fe21d9a0dbc2450ab506d60da82c90376323c6a682bf06d6344c1268b46836b06ec10485df036a06ec2ef854f006e0df42ee822b1a5d06d605d854f006e0df4164818b06ce0dac2ed827d0f6a06841148203036a06dc0d98b61040a081c37d427d81761c42104c5df0a9e00dc1be876d0fa2080c164836706d62bcc55c827d041206e22efc2a9054e32ba0ddc1bb0bbe09441e98caa8fa308cc65645df81060b241b583d51a960a9c05d87d104062d1c0dcc54f006e0df40c581b3037233e2101c36706d20dac5f38b5704062b8a0ddc1bb0a9e00dc1be8d3d19460a9c6d582330bb906ee2ef8cad1a96153c01b82a70376068c3f2c22b1a5906ee1be81ba8fa3153c01b837d0edb08a42ee45df8466177c647876d0e561e741ee8cab02ba1a74278848b0932329c105c0bf04151db62a7803706d2) (ReplayFast.packedGroup 6 0x34f669e8d449e570c642de4f0b84ea28ba75cd12f1e793a461da8f309b932c2413782fb156a071456f4dc58b8a154c78381ff1bba37246e28d809b97013c8844dc58362371431382d70c8d37266ee81ff161236ec1da81c71fe63c226e3c0631fe537160e281c71fe62b7c6dfc3b51e1136ee1378ac29b73110421a8e6d22e23cca6dac2751b5728c46d58a2e9a5f14942918d2e85af1fb43fb875d0ef60b5c0b183749b630c6404685bc9b5f0c641124dab873e28d26cfc6e30d0119f61ba867d0ee9352e36286bd1a95313e36986c50da21af408d9183189e35d26c7c2751455360629285230b8135f60c386809aeb05dc8718d73810e098a6b4c39f0821359e1378275144d357613a8a289a9b189c3214d4b8bfe17f458f8ce5167533d60c38cf49a930bfc56b4d41823e09bc17d8aaf08ca2b1a69ed0ff0b7934be89985c09a533dbc89081aa99eb1bac8f481aa99cb138c34f468984de2ad2343c2751479171e29485250da235140548a5f010e02745a091b48417032c21541a7877e430a0d1c525034e082c2e3823b045e15547828edb010e088c12e82731a5e08ec1178edb0a4a021c111825d1d9e07840d145c78d7a069c10586c50aaa171c343836d0aa21a846728f108d0f1af436285510d422cec3438a3b0b0234a459c46879e0a0bf456b45c7841614942e3855306da3c1c1ea912f1e151a0637d850c8b8f1af410586c50d963c142a886a10b4a2f8c2c0826f167a2b1417d8aef08cb0714140420b8aa20bcc36286bd0d421554343823b19ea082c59d86810d121a147a5846503fa16046f58b39160e0ee47a286490a1e1fd48f38b3284171b1435e86a10aaa1a1c67a820b0d0a154c0fe85c69a67189c32345c7847609bc56291330a4a44bc205850f07d30fa479583d71e490fa61ea83dd1e75082e2e285c719ea08ec17985af08ca07f42c08deb04162cf458583b50c921fd458b879907aa0fa2105c5c71e8a1a241058f4a99eb08ec67a823b0b4a2f8a343c5550d0d343e7f9800f00c2476a02cc0591fe52f8e13a8a3e8d0f154c2928d0e84bf464428641a79a6615440d385551a25069e69986c50d7a1a845f18d331a6e069c0fe8de90aa63cb47a686c50d7a1a8412f8b3b160e1a1c1dc8f4904163d0a12fcd330d8a1af43508d37034e3d3429381f30da61b441378d3d1a92097c6a58d4d15b60d0415e82a5136639cc6a08f009a9b0d0c1a48d05012e267a6a5c6c50d7a1a842ab4d498a4a301a69ecd49225634f44ce8349158935266a28ac5066e2aca6a2c0a904c5069e36286bd0d422f8c0d38d050aad3506095861d05ba060269ec32b02e2098a69bc65d0b1934ce2aa8f1e9a5f01f464b4d2995ae347e2fe82ff204d344e1b68f0e8aaf155c57dc34306622bea688ca3f066e28b2687cf1307aa44bc78b4d0d82b20372685cad706622bda684c26f1339341629385250d8a1b4468280870446027412f812b065246d416e80c905253416195912b026602722abcadb066e2b220d1c5250d8a1af46828a3b0d4208ec11785571e263b6c1ea8a5f1e2e1b140d183ca9a0b28ec2d58aac97c709cc5f14d03947e0d0c5144d0180b20eba5f1c347067e2f8a67accf51675338e292852319c533ee51f8349130d33e612e8c0699eb0d0c56b4cf196760cdc57b4ce58d0a2cea671c25d03a6005c1114cdd811a088a62ac02f18a905b627c816c989b1b1462642078552081a1f0c6d907c1335e159927294d306148f244d389a629a2404d25310112f9e0668be6977f06145df47e9896a1fa2167c367059d334e051924298fb049490c478787f61e1a284c4f50a111afe0818c7c88c3118435f428181f60a023e2c33d23fd1d861aa87608b9f06142e7418d831a1f120d5c6eb219d00ee01d81aa91bf13fc87048db91be23ac1fc88da905720ac1fc8826999f24e41f9894a999709ac13688429977065c0ca835d19730d94095832c996b004c00a9194996732cc70f83d50732386a659c525225d32be2ca820e995b16f410f4cab808a056c0784ca7818203c2651c5650ace1b5264fc62705a9325e2aa81fe99270e945e583ee97bb1b9c2d2912517b906ae0fd81aa991f1b2c36285f52329322e29885290b09107e03083ac82030064080841e991315b41d74c8180ba060263ec1cb05dd31ee053818098f331e415382bf203531e676082a91d2931d663a82a9054e3ae263ace91057e4062632c1fb231131560ef8d9e98a70b240ef81db18c1313e8ba90d303a92f9e0ba81730be20a525dfc4b523812eae5d583dd07aa41aa5d5d05907ae41525cfc331066a275a160c27b05812e2e0fc81a896af3afc7a082bf218d2d0604b809321c5297e043822491ef1af4362869e91e71fac90088a589fe23ca3ffc07d012e024c3fdd0e302351fa6091818502911f960c191f48fc31b8c8e247d9857e0aac65d47d38bd21852019c03321ea06823e8c45909d51ed612086a88f3f06243da91510f891e1602081ac8eff44dc0d0476d82b213aa3b4c7370e091d9e01b87d88ecb055c868475782b21ce627e84ff0e23116c275449982ae0d92228c45109311a0e02687fe80a30f94028445382b613f427f84630d0510962298424874f031414a413f8a9e04fa028c0510ac60e9a35fc4570d7d1bee8c886468cff04ec33f46bf8d8e1afc27e84ff09d213ac0ae86a08caf)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1435e82d105bb154435042d18d0e05341368ac10152014c0ed81e70da61b143688b3b0e3a26bc0c1834922a61dd43bc875f0e3e13543f2814915ee059c08e8329030209e416e82d115d51c76343814d04da2b0405485c900a607a40cc85290a4a1b4c3688093012e44bc39d80970d7a145405a871d1a0a33c238ed1dd1c5e0f5c719468784ea05322e4c053029a079c2e48275166609b40c386eb15822c4c284832f04c212461ba89af0ef21f0c24886c50d7a12b4263869f0c222c7a284c6c50d7a1a8435285f70c1a12b459c923b0a111726029814d03b6079c13a8b3302c32c4c3758187167614a40b089af069213341ba87790f8612461fa83a482c309b45608b1301521bac0c38b3b0da2024c04b8ec915d60fd426483a50f7e1f1c3af877b23e206ac5938cf1020a46d20a6c0530a4a28ec5f18d67146205842e4912f07ee313c4c38183029a1a1c1978d5d19ca1a7426c84e311e228dc51980dd0e2e1c7409183bf01b61ebc39f83df1d7a10d42484ce58d8a1af42a8869e8d0f261c36286bd0d423574308860d068228cc06e868701b60bfc74d4c4f815214a436286bd0126025c76484e508261a9405a8157189d17260298a3b17c605846b38a310152149c29286d30d8a1b4451f85c9130e33ec6728361225e47bc51b8137095612a406584d70ea645b2672ca3b146233941fd8f0a99cb13542d285cfa0fa143c83a45c9947e359c05485290a461b4c3688093012e3b242d285cf19ca054c2e44ce59ace02a404b80931d92363c81282f51ab9173e6b380a90a52148c1b68d11236a04141d58db52079058651886e91472061c0b08d75130e33942e787bd0f8e1c643bd8edf065e052c0d582b31ab93b7e36286bd0d42357430883411466036c0a54d759ace02a429485230da61b4404980971d9235d40a9835703023b7689085bc9aeb359c29485230da61b1436886bd0d4a05542e4c181224235d20b0ca39147e28c41fe81870dd216bc2d284c9074a1f043ee85c8829b1b1435e84ad09a23cea0a5c14b02c20532672c6c50d7a12b42638f3a97c70bcc51d8d670dd228c476e8be3065e09841b2898703060dd43bc87c30e3e173c51c855111e323dc67288f08b9f0ff41d285cf098e18445194261815214a429186d30da2054c04b82611aea06025f1cedd14761ba46b382f300a614a436286bd1dbe261c0c1834106ea1de43b9871f0fae3cdc5f186a10d4a1844478c4ad11e228ca79bc5a509aa1a4c15f814c9dbf02a436986d10126025c764830921c60604094906a9dbb357451d45cf87fa0e942e784ad11ee28fa76cc5fb14653b2636986d121ca46d40c085bd024e07340144d4b8bee352a75cc0db2339098636286d10d7a1b2c17082608d1b1ff43464e979d2e0afc1538fb920aa407274bcec91cfe0aa452f83151d2d350626685cf226a0532029c05300fa3ae267cc22f1db101ee097807a834705741b240539d7235040d185290da61b4401c8a51016a02bc67c8d451b62014c0438f3699f315542a9852519c633e476e90f500b23b7a79bc02901ee060275cd01b1a82443464b8eb90aaa154c2928f369d7315542a9852519f243ac292825d1dba0f641e78eb8a243017c0ea510d9a822944054906b0b193b7e1d98ede9e6f102c897850f1e913bf622b83969cdb3cdc73682ab1df93b7676e8f2c9dbf3b7c1178f3483ef07dc88750eb8aa6149460390eb1dc2441488683b91dbb08bc76e510584e64412888c6271b3d44368a78de907723d0a528c27314a143d613990f4a20b09ac5b750ff826e0cb2556c6c50d7a2a9c0d586eb030e1de43e183a5095a130c2648a9923ae2ab27a4c3e91e7a3cb41e98f4894a309c41358a50a1fb018c0e950f584e22a1a170c05f05c135ce0558d72a1d737a480cc22f1bad3cae13e8dea99f333e4770cf43045e3b82748cde51d223c9a672c6c50d7a33926d8c1711b62098a23ac06108ea0ec26dfc26b170934f63ad871a969709ac5a540ad815a1b4c36883b1227e005c79540ad8da61b4423a8c89002e02b469e4db98152352620580b69a8315546a090191a9201f46a4858d0a4e15442a98b13160e016423f84851b722c9a6a4c52321d607fc2c0855316722c1c6a48f331b7d43ae2c685510aa62c4c2938523160e11fc2428b27075636e658f839f1e4636e479b50e18db217f4321501982324062867d0ef030140660d185250a4640646a081a3219e437651d826d158202a4179832f0da61b4459c83090dca03ec0c0811d02a626bc1ad8183026e0dd459787790e3e12fc0a450cf9a8228ec1368ac1015241ae05b8dc5890e102a6a0c5552036350403e85511aba163402c847f022a36d47368f09056e3cda6a0c1a30aaa406c19785250a461b2c835858103fe37146a090c3038a1702861c2ff05ea2bb26e2c5811b8a3c3a835c5552036154c2a885270a463c2c2c6848508fe0eac6da8dbf1bc63c8c79b8db903da28ca6dfcf071b7e377282ac31514bd3cae0308d3c8e83003c79841c18e820702029c6d30da2005c0298f2b1a890b8617081d4a037068c29285231a6e07f480ccd2f0b8207cc2a886c50d7a171c04b83650816143c34f4f4b85e60cbc36286bd159609bc55a85c72266025c1b289a508161a7c0c184d909c60dd45818aff0ef21c7c7e44f3ba3ae28ca799c063075d3cc604281530139) (ReplayFast.packedGroup 6 0x2ab6557826d14512a9651c8a9187ea28c2533d1fd237528ee55b83f5157d276e1158e0287c7133c1c783e28c1b1834350832f19e9138627091de8d271244349468d96ce2dcc5a98b5f09f616ac36c85fd0d1923c6371850c901f48ac0a24107820e0bc2404c4ab089613ca3eac34d1a811f3e7db824d1f051a36313868c8b7b35cc2de468d8cc64934346474da26a470239fcc791e8a39bc1558efe82c30584795473b8dba13148e0473593b60fba38ec4b7077e424a381c4cd069234a2343c2fb1a6517262018b0507f62c422e3c16f05e1164e25484a3026245b22c0c33f19e9156637591d90355146e1cf8625082112463eb87ee88e31b9c28644278dce141216dcc751cd9053656383411341020e1a08cf480ab05ac1f74053829a29446b3826d158100ae295805500fa14ac0298055005608e41158d81046e149416d85510b02020c1398c2f1766109c2e3803f1d2d109e36286bd21021a842fe8c308343483c03440ad87f233d2041cd810a56014c02a802b05b635142928a5f1ae6154c2a8823904560684054824b046e07642a185230da61b4405b912f084e36c4056818102123a5c041840a884f154c71a905b076a343c83242db847208ac0f981a1833207fc2a885530362071c12e8fb9092232247ce81a1245e013c7d8427d884e39520d0c52304f9020e16d81a11c86392c01b8082834300bc0d0872b0e6e1a1a13fc31f030100ae295805500fa00aa0c6c0cd030100ae2958055031a0c1c0c6802b160e14ac0298b3904fe11c4599427f80562ce413f852b00aa076402985250a86148c2e0824b04ee1d34396819d033e352c01b85510aa63912238c2f307fe061c67a86e30a1a1efc3f882f30c920aec56b427f805614ac02a81d900a614942a18523005e067c397874f04ee092c2e0418d805614ac02a81d900a606642a181ff0aa6160459c8d810496071413b8aeb0e9a0bec396819f005e00dc70d402b831a14ac0158d80831b14ac02a81d900a60664292854303fe154c2c0818d1b9209fc70d8e2707aa44bc70f427f805e146a104c3411a5106362918d2f0a56014c0cc805503fe3ccc2c0855303b214942a1912f1b02092c12e81c50816082413f8e1b1c7637fc861818d22a2067213fc24b0a46150c01b819f0e56001c13f8471031a394213fc3d50a1e0f74727420983b200bc0cf872b0e66001c385827f0412420c0c68fa684ff07641da85c904fe49c4657438184de2afa13fc3d51f5906260268c5480571564292805300aa34bc89780b103e6154c2a881d90312150c368824b1a8a35cc52f871d0e6a343c39d8df11c76391471c83810b2609fc2b187370e061c9c39585db033e385401583151a091cee01b819f0e561cdc39d827f07aa37ca39dc3d51c8d1cd6292805503e6351452f8d73049644bc058855303b2014c2a186d1005e067c39587370816343c39f873504fe143c39d47358a1e1cd239fc3b507aa0f7428790a88e773dac1eb8f708e6b42241eb90828e3b14940f98d4514be08046b9824b1a5e02c42a981d90a861b4438e84911c8600dc0cf872b0e6e09fc6878e4a8e3b14946a28a5f1ae6092c89780b10aa6150c368802f033e1cac39b840b1a1e0b6c343c5c904fe422a2e4c3b52156143c1e990b48ab3015469781f30b02154c2a88b090dc2149489780530a861b1435e85590b4a2c2c7a586a08ab315647288e4307a6102c2878e5c8ab31a0c7b98f7d07a6102c2878f86810709fc04181a08a13041c17744d78ab21caa248ce0304ba37e2001c7cf0faa001c39a8003033d11c612e827c884f42641da90ae84ff158c13f42d19f523ebc1da8e0084c3060c1a49152834f183447b414d94a2359c51d4055829a09c402a814d14a202a4029822b047208dc29286c5084e11c4548912f04c2266424880b5150e0b446d8850f0952069c55244918da61b4439d8d2e84c302a429486d30da20982238c2730299069e25f81a685b73dcc16d8df885a3154c168442794a202a429286d30d8a1b447d18a5f04e62a44897906d077e2a9409b84a909560ca40c084d708e2109a02ac14d04e2014c0a6805504e608dc5488aa71332061c37584cb07ea0e9455687bd0e32052c1598a6685b70ed47bc42d18a46338c13ecf331c063eac1da8fb080ab053452880a900a608ac11c82370a521b4c3688093012e3b2402a826182a62d040c04055812e02a429485270a4a1b143688fa314be46d409583290192203c02a8db882c3066413e8dd5054e385a0a6c053029a07a40ed81e70a4a09840b0868704da2b040548b1305b626bc2848b3b225e172424886d30da20b4438e873b80723cc48bd471d9c3e154c1ea8e1a8b931b1435e82dc8a13060c29385250da61b1436886df06920dd43bc871f225e13540a4811d0246060459784ab0952032c26b80fd22d90b6e58980a90a52024c04b8ec905b612461f98b0685b71b1436886bd05a232cc05a88091ebd0b4682580b51c4d0586029814d03ce09d4599826d030e1bac5608b1302c2142419782d1092105860ed81e702c10b4605485290a461b4c3688093012e054c1ab81811d923b72130c053029a07a40ed85250d8a1b4435e85c90d0e09b45608b1305a209844d78365225e2b5c38e869d09b2138c5978b1f1a1a0efc06d8ebd1cf2373c154880905b63a4a38ec6c50d7a1a7c30690dc85a3)) (q (ReplayFast.packedGroup 6 0x2b6c1978787029a189c43f86428bd30bfc2ff86e30bd22cec4d086270c861fd43e184c31edd17a662785ff0b7216dc36580fb06060a0417682eb0d7e2ab459d88190a821e1c2f490db06b6409a556c3650c2e26cc1a09026933b1114556844505fe2c6c59d826d13392cee26382089637261c51384c7068230ca573c445163a16dc36285af159e061c55c8b0d01461b8c17f8ae716760fd428687bb0f220fb41de84e116352cee57d80ad15fd2b9e4d384cb041126be1f1800d16722ccc58f8d0b135e2ce458f86c50d7a2b5c17f8c4f15ce2cea627c4c5189d342e2638ad704130bfc1044d0983060d248a9860315d533761f99236992714bc29a85c08f6313ec63e86650f612c6e58683bf1635201e0a3880722c911b61df81250cca446c236840d04f2323a573cb1f098634a41978d0b0d4204ac8914ae18836237a408cab115c22b9c1fa8cd28f0f1e1c400cc93133e0cd45644787865e16e42db86c510021c9c3c3834110311e1e36986c50da21b2c8ca8811032a065c3c34c9386820cc44d14abd815a2c2a400c289064e337419447a782ee02da3c7c885110646523c3cdb505e10f8e1f184870f0d0f8e1f184850f0f170c344c00d19f50f8e222838119260f8c6878c2f088a170c029868908fe3574201830700fa1e1c684878f1b6218a407a880108d61e9c3dd8d4c9003103420788df15791e3e36286bd01f6046c32a86a102b61a7a3c3c6e7088a170c029807d001a1b4c3688185098e463c06d87bb0f7a1e4438c8787035e20040ff811d0f1e36ea3c3c09f0f0e35d2687c4450702343c6174dc981fa12226ddc6d30d8a1b4435e917503ae016c07c81810236047406a81449a1f11146498dbb0dce17fc2018dcf0fea343c22285c300a6003436986c50da21af43658dc89b9f1f0c6a6c4c3084d343e6d882ff1a990f8e2228c930702343c2018381098a1a2421387bd0f1a0f8a6e4c28122ea16121f1c5a507c50ce6090833922ad36d60b7832c957b09bc55e4db184de2ac26bac26f156d0bae0c9819705d5359e2cd8c068f631ec43e54d5d84de2aea699d2050301343e1378ac499f715942c24c9384de2ae2617c26f155d2f8e0c386eb05f614343e787be95d71b642fd864290ff17dc350444590fe121c2224a55802a008c04e487f8b7616fc006858490f703d46b447cf8fe20e842fb91c48e4f220443e85408d630bd40414445815211142dd86ad80fa3522324cd5d15e117ce0cb838b0be61502322c89d113e1502306c897113215022fcc155013911162dd800d0b7e16221d0c62901ea1b1436587ab0ebe0e821e1c195032635121d0c46b15b2103413c85f4805719243568644801b00ac2bf83a1001a00ac2dd827104d633ea1e0c26b1a650e86015857f001a00ac2dd8aeb15ed0036006802b0b76149c29285230aa2154c2be857f0aaa17446038a6701b230c457b81a7249211f424183ab0742295426c83c70846359c55b8abb15722af41cf840f21590e861d0826d1db21f3a1d0cab715762ae41cf85fb2161069e6178a3881b3343c770400d805616ec06c81a704e200ac2bf802b0b76069c135800d0afa294a0d3c00d005616ec36286bd034e07641368c31155e0bf41d0860d15890e860c386eb0992476417e9250834f00ac2bf802b001a0e840c386eb0a0616ec2d78a311862028c1d18c93095a2f8c0d38a3e874711fc6d543a18b7615f456142dd8dba445a006c02b0b76003406cc0d904d635d206cc503165d00360068271005615fc01585bb001a09ac16e8a4081af09b4557400d85ba1b8c01585bb0a861b142d786cb030e2b2c5578acd10fe21ec28687bf0f761ef43d187f10f221f5c91c921b1a960ef41e083c3073a0e841d1839f15a203f423b8479081a2b3c35884c3071e2b6c221844509c217e44cf872701ae036400646b18dc617ec26286490c7e0db4358868e8b030cdc33185fb0d1d0b7601585bb0b020b741388a3b8a0628ea16ec58104e20b726c7c3bd09c116062c0826b1b1d32ae0628caa9b1f140c59782dd9b1e0bfc36286bd19ea0cbc16e4cab88b632aa6c7c02b0b76149436282ff19ea2bee197834315f60d044d98c0722550d4637185ff09860d426aec33119e9160601585bb1aba0bfc2c08d758a060ffc5b34d5d805616ec2bf8a2699ef1fd41cf80f519ed1fa6570840907e6301c3e74507830a141c3de87190fd12cc66ae8b309ae70d5c350408b8116088a6b3c26d146628dc9138a309abb1e446694c3384da34a451c4a55986609ac1388a5498672b141368a3e984730cc61185ff176d30761ff83f518391e4e63e879319a5352e5668d4199a62b4a5b3cb6d07ea2d9a687c2391a1d344607a8d10995f028c39ac0f50e691a4e3498239195d34ce1388a4a9a5f180408f4d1187e61cd2687cfb504563d0a349c6d90d261922682cb7d07e62dc267dca4907e6291a678c3f314b92d165a183f3168933961358271149d338e1fa8c92996730ac1f98c3a995f08bc6038ee48e6b0e7c314873498f3112c2554c7584e209ac5294c5584e209ac5234aeb95d609b41f98ab6989f0d0c6944c31947a09b45614c2f84da2afa57bcaf7145d2f8e2648a388a430f142904b2f965e0ffc1f98b1096bf0d0c0564b4187e62b32597cb0507ea2bf21a8c3510a092bde1368ab495d728c41f98a2e954b2a9451dc26d1475) (ReplayFast.packedGroup 6 0x16441f782ff11b9164617f88e087df0e7c1f787950f221eac3dd85911ad12a96419896f11ce13341044a3b985630ec623873518052276365889c8b2f16bc23c89db232a182c47b859719ea2ef45e88b950e6a2ec24edccf51216253449d873512d1165e2d784ad09ba33d43ea84f90c4a165c4ed8c051346309a2cbcc3718122fcc372859693b7189439a8bfd17d2268e37287b08fab310c61a8bf9181e1b942fcc6270f611046042919e851f0c5c147405d80ba0eba02ac625073e0154208434b810a17e2144c34b05111c064ed8de88d5b166c111469384f62b62344d17503ad0d2e1a586888d1b06143ea45f581521ab21a5ca3b0d9601f42049249016e120c0bb85f51476102403e80b7013e11f42dd814d0b5e0d2c1358b7d16ba2dc45c183a19a0a1cd21a5ca3b154a0e84006840900fa16ec2dc80b7014e075c92484ad0b6e301c0a685af035e268c72f8aad03fe0bcc5a2833f06961a341f98b7e87430034204807d0b7602dc23e80a502ee027c2db9249180e053440384d9013a00fc65a80410dca046c06c82f3168a0e842fb802b0fee1dec1ed89bd07e626ea1d0c5bb0d260fcc5bb8b5516ea26f427b8123074203d40c187008d272d4c5b489bb07421dd41ed434b86961a4a556c6c5133a2ab255bc99d065a0a4c0cb853b24092ab605b8171014e0294195832d06ca32ec14980970a7600a251dc5d10b6e16ec006814d154a28ec5b383ff07e62de2552c26b02992a4611c8fa294d3053c04e4a3b980e268a4d7c33f0159268e0d780d89343182c647844b11ed2676013802524264652478ca0b07e628021d1c5b70b721b14365817102ee029c1d1832c913f009c0638c8e913b11dc1c586d30da21b2c8ca8105020234ca349c5fd0d2521ee4e783f31399206619f811e900f139492447e98bee00aa3a5c6610982048c40344f58dc613d446a88e111b2237431383f9249a1d2a3a6ce61045e39ca393c4cd0e9a29a2160c1210bfe036c1608d3d02851bee1178eda87c708e41158e7e834f23c431286fa829b05341f18583034d17a61a08fc8888b0e3c75743a3991217cc23b41a7888a05341f18487034e1fa457b872710f617a42d78a2714620e8c0c386eb103121ee2dc86cb01f60bbc3e7c5d114cd1c9e0a68445060a2bdc3f487270bd311fc3e785e904da061c3758629156e14345e9887a8e4f11140a68af70a060c142d78a2b0e4e11fc3e743e3829a0f8c2228ac1113a121c599489d88fe2c9c58385af030e1bac43f8b1291331e643bc487f87f20e7c40cc8190a191e1e2b28588829b0f8c222800d0b5e05343c38ac31672227444f8b1508f22ca46188b0910fe2bb4241878f166921fe03e91950d9603ec18192030236174414580ef240a02da3c3c14d090605343448479051201f42e880b702ee029443f889915d22c4459287871609226623c86e3030e2264312899d165e1a024cec2ff05f62b1a44cc1870dc62c3c5808ae507f2189c17d868090ff0c0c08d80ef01da027240ccbcb24351fa651d8a908f9f28d41368aba8f1f028c1fc87348e4f28e45138a31152232ba0a6c3e3088a05343938b391862102403e80b702ee11f4594924915862c540518b090b5e1b2c2fa8d1115d91c9e0a6868908120a2403e80b7014e05dc04f85b908fa0eac22285b7180e492400686c50d9606bc2fa81d703fe0bcc08b87270f1e1f3c01587f50fda1fdc3d6875d0ef61fa45668ac715a22046313887a8fd31b9420480b702e211f492483db0fd2204413c827b065a1fe44d184e50c2d204637283db15b2327c4d4816309ca2bec1ba47f98e7e05841db82da8fd3492455889a109ca185c3f447cf8b5e17fc5668ac715a22d0439a478f961a2b8c58c87878dca189c67b86868e4f2bfc4458b0111122b7c56586e5232a189407a87cf0d0e1dd43fa83db0f5a269423584db081e2c0a2fac3032406046c062926a87b7060c1a0837485131a242dc800d0b1505364d7814d166a2c84222800d0b6e16e43228c31051226c4603889f113a047c3c390c3189e20641ed913919ea0cc457c42898d96047c3758187098e463c1a087bd1a521c6417990c30672480c1448af88bd32ac41368a2a8837064c0c881fe829b26bc57385b90b6e111400686c50b5e1b2c0a68abf112e2264588860d15aa069c27d85ff0dca0bfc2f489ad0f0e2ba431386430fea1fb43fb87ad0f321d74394877b08362cbc66992391b1e2cb220dc62715aa0bfc372861715f62cdc1ba8b050cc2058c43d8b2d193e2c9413c841b0be917a617f86e50bfe060c1a0837507c31dd43f8802a829b26bc57385b90b6e1114006814d0bd221f455788810e4e061c1368a290f0e2b1c313878f05f60f8456d478f958e00342db85b90e4e111455786e3165e130c2828be30f762b443c88ae11a951e1e03e86d30da21b2c07d830305da046c35f828b01d61fe469945e985fe17a44d78ae70bfe05343718445001a061c627878710322cbc28687bf0f761fc43c886430fc2189c3c78ae515c2204240cc5b7088a1b1458b8afb15791e1e4d7800d0d9603ec18182ed21f21744597904c8bd326bc57385ff0dc6111417f8187154a48ec286414d8dc626bc57385b90b6e111400686cb133a17a4393899f00fa131c8c787bf0fe2053417982fb158e03ec901811b051643420a6c99f0dc61b1435e87031a52))) (q (q (ReplayFast.packedGroup 6 0xf6a3cdc38f08911e563eb868a8bf317e401441a78dc6069a3adce29076a40d23acc3f90dc62af23a5ce91056a1c2684d90b1076a395a37fc6270d551abe31382fb0b511aae3728d7c8d1b09343cf46898e3e052a31fc1830c7d19f60c3850c8c7f0d042d440f580fa03d2305c60b07ea0ffc497425981460962308c1830b5117e636986d10192063203dc13300f5170637283748b37166c25545a98dca19f22cdc4a9082e13ca2cbc62516b115b6053806489eb1b14122832908d9066e017910b033511b62cd82268207029c0818064828b33d40a2446b92a20fcc4a0440786620d041a189f4869b2e7c60b89f1069a2e921d1c6e515ed0b0e17f8bf0828b2a9461440f581ea0512160c0c521a105b62b683aa828b1b4c36286d10d7a328c67d85250b8103d614480950132026c0ec86c50b7216dc5608145058613d41798303022e044423583f1016e05c42bf82c1249203d4124863f044d03d623e92490b720fc405b805d02e2027c1448099012a2b0404d86c5048a456407a835f09e2267430884ab0a7a45b207ac32f095a11f428183f105120d5426c83a311e2047c0c1868915ee052435787170dfe05b413c87f9184a03d45f8416d83061a240a487170ec62bdc355831102da30421d1c5af07461b942d486e507e2170c2d7816105b61fe42cb804f00e2189438486470f361fd43f687f7080e1e2c3b1877b07b620a441389eb08da27ea1d1c2790dca0e8c2d4c87b0bf2060c312867c87471b942cb86250c8e1fd43f687f70f5a1d743bd8ad906ea0f6c0b189e31ad22782160c5b907e202dc02e8171091222740ca81970a7a236c6678249074618643fc882b030e0cbc49f893111fa0b0448a44f5812a16dc04c809b03fe17442bf8193016e16a40bb802721a2046a235c14505860a2404a8ac10b6e16e404d86c508d6092411384f50812492405b81710afe18fe19490f90be63dd425584f089eb0a240a2846b0492065408882c30b72025404c84890ba202dc0b8805d0afe2272235c11706060bcc144814501320b0c1cb85b70b72026c36285af048a13d4204924908fa02dc04f81710afe07cc2358ab706bd11ae1d59159095a0914197835509b211ac08f873f04f217cc31f816d140227a439a8a0a82db060c344814915ee05b438b86ab201a2faa344c1230242304a31fcc25170630fc168824d1ced11ae26c84ad0dca18fc2fc86250c8e1fd43fb87ad0ef60dd40b1818308d6274420789d48bf32eec5d08b910bf22f3a31fc6e50e7e09e42cb86250c8e1fd43f687f70f5a1e643ae877b15b20f6c4f0805513c5165e372859713ca27bc50285f91425165e57b81230242303227ac32f0222045c18182f30512051404c82c3012a2b0424484f50ba202da2c8c9d715f22f1a27ac5b90d8a1b2c0b880b100ba11dc2bf9113113a009429e84290c3212a439f84ad1a5223aa161c14505120b0c1f8857f073202dc053817702e2120c04a8ac10b6e16e404d86c50b22045c27a82490f2a089c19485f30fa612ac55644f5812a2b0404c809b048a13d22c8c48303fe046c0c9845f08b63bd447b860b07ea16444a844f5865e05c424184790d8a0bcc181863f0b2e065c667832d09ea0d7a2cbc6110b2e0d7a31fc8f11966132c694461182e21b144ce832d15c248122cbc32f06aa13d42cb860b929a0fcc49d459789ea1b940b886c50d7a16bc90291950832268430584ab04f21a7c25687d50c4a191c3f687f70eba1dec56c83750306279a27acd29035612b43ba88f70fe21fa2161c289028a17442bf8399016e029c0b8809f08f2120c04a8ac10b6e16e404d86c50b5e0b0c1248795032a089c19485f3095613bc3e9846701aa13d477a42c3851205142e8857f016e029c0bb8171013e11e42418095158216dc2dc809901361b142d786cb048a0b0c18182eb240616a408d87f30be603548fc84ab09eb1d2c34642c38512091419781450ba215fc05b80a7013e11e42418099013616bc34481ff05e633d451d82c31296242449c873512cd0b0e2d7809f065e120c23c89db240a26742cb835e8503184447b41458512025456085b90132026c36286cb032206641218247034a46c42e880b7013e05c40bb80a700ba07e40f8832b0236227414087f301aa113c25584f5091243449248027095a323c2fb8b03028a23c408f834102961c6c38b875b0f5e0b0c17a8beb17ee2fec2498bfe828b1b943ac887b028a1c6c3f8863f0d0e18945c8414583061f940a2812317451d6637282ff00561fd43f787f70f5a1d643bd82c307b60cc44ef89eb13da20444f74b0396060db483a905707aa41a2581d04b205a2bee1ea904089eb03542d784830f2a117c77a8b0709ea34144b6890f128225443c7897c89eb2c0c60e818715f613d2583d00f0e96047a346c11f107a2614346897c960725fc4768afb8686347a512c3410686289257cc6271a112bde0c18341243a0f6a4efc3410662277a573cb9f174a0d044f84ae18a760a4a4dcc341066226e24ecc9f313b20cd45d349f386820cc44f946898da61b1436886bd0d112b062cc83ca954b09bc5b6474b8e962aec552897f10760d344764aa58dc62a942c88abd8c4a0fba55dc829068223722c8c82d12a616443814aad89de119a3cac6c50d7a3dd422c86a48e971e544bf883b12e623b40c1874a8f2b1b8c552862519ea) (ReplayFast.packedGroup 6 0x31bc0f18003048e35b41868b51148a0b1c0fc8d548007346c1648a4318de078c02685451a76364c0db8d070b2a32d414b822918a20d9c1b58cc5001209242a48003005e055c0e0819f09ae0d7c040807f0e5615842af867b000e1cdc2d6820d037a171418782cd04f61adc4da81830e45290e5588d1b036e32d41b3836b15662ae40fe8a4314892ae666281b70a8a34ec68d8cb505920da41b58d55058e0a6c59f4a43836e151469d8d1b196a0da41b58a4304f62902559cab10a8a34ec68d81b7196a341c14b836706d6091c0fd8d6d061a2912558cd1b0592076c6328cc4836f346c1648297048633140ed81b71ada151469d82a10452364c2a4819d0e661c2c1b5836718ba360c1e88d87016a31bc0268069805e01a214bc55b1b26346c1b3836906d6341c65a822f15662ac414b8aaf176a09ec69d4297999e35b41b4836b15620d9c5598c9b052e34ec13d8aae852f1b241b386c106d20dac14b92851b16365c1ae835b08721a7c2738ab8999f0dac1b38ab30d921b041978337061a2b1469d92850d41070668382c9196a076c0e04cb5859209346834cb38de61752657c65522910c8607d83690641242607d83690c720c8636a82f106422f9a3eac5b5195d1dfe17c81b31e9d14762808c3e8a3314641cc8d908a3313fc89d8da907aa370a28bc65509190e0e2a6877f0c11083e2ec83828383147428c85170382083a28ec19f09ae1cac28e8007041d135e26b819e85ef0bdc13d86270cc61f543ae8763121112e625c8492994706148e34c3f8ad20eaa09ac135187d32260fa858c988715442c246f58dea1bc430b4c4185824612301c6030c8130fe0988028879b0f342a04c378cd612aa61ac137241119be33786730a8118c62b386310a810a0e2f082828ab3061c2ac4c3386d218bc36a4c318afa15dc2a04c29801a1752612d0d303ad2f8661282bf05523a3a18dc31b17c1309673582ab1df5308e29685250b1530762f882909837308c6088bad0bfa308260bcc1712c626142ff88f8982f30444b085fd11c9304e86790f28157005c05581d521e530462fd8d2e8bd717bc2f586d4981f18c436a85ef08ed01767f9856900ba018c8794c0d8ad607522f2c5e50bc61b52604c1f3232d3016336832c98071bcc8834bfd814645f249cc6f70812441a316c6e9030e101449c462b8c5a18ac2a04571860a202a1e6c0210799108637785d480e709b41a4820280e31084255400180e60004038416d875605b42b886d497f7328c2c2475b8eb640fa5fbd1ab02da09a2132c265005246bc02b826897e303ec08d4beb8a6614ac2c24be991162f8e56583431615222e19f8347176d2226444888b005127fe4ff8fdf2006110474342d5881e0e7c8304047808e0e5a0b3c7750ee21d7c3b1816705a911c6370840508e12f4e3728bcb830e24e25e3c57d0aee199a5d4c5790afe199a072c54f086e037e05e915c800b039400280de973f07cc69b4999931209bc4cc4aa7973e2a9a3d4c4af0f512ade3788ab6974f16d490d41018c620402270c66b09c1142631c85088aeb15d487e4ba386ae44b25c8cb9106020be45f84b6f87a240aa5b0c96b12ea103c4af45998b320f1a543ca8704ea09b45b74b1b88020ffc1f98c388adf015c2b749eb897e132c62043f793d60fda4dfcb61066a26fa58ccb19163639d258cc435088239c249fcb19127e3ffa4ffc9ff1d1610ec74149ff887e10f47f149f784da09d45c043f793ee0fdc4ff4b9f84da09d45c24b9195120bec5364b7f97223c3c5bf8de897232e445bf81dd1bf12e4671381df1ec12dfe0f581e51da92de67c091291ca92dde800915b0b952dd60ca819104912a66525826f1531066e0f4819a96d33a7475184351d412d9e0f58dec96b310d473e4b559c9a0f3c1ec8e5096830f3c7be456f8ade074a59dd0f70a9a153c7f14b399672110421b904e967340d421c902e964f2c9c6e68dd3086a3752593cb27088210dc72d4b279c8a10e471f4b1b886e3d1a556c1df15592c667ff843908823f72050c011014118262ec8608961f3ca473584391e5d29261358a48960f384c581cdd9046637ea504ca091fb62c0c7034a0994122c0c1d98e08941328247064b03876e0ee47eb4af19ff208cc7c84ae5830a48b253dca7b066a2662553caa704de293a570c05d016d2a1e523826f150d12362468488957b0fd460d4ab789c61452556c04d15491ab612e86ac954b00bc91445f9832e17e251dc547228928261da8fe4940b3f047e183b51c0927be7f08fe9076a384a4f6c9ef13d927ee1e883d91fb127d67c682331dd527c677682331f1d27be76b8f9304623bca4f6cf8b1fa608cc77449eb88020fcc50449e593ca0d1419a8af093cb269419989ea93c7060c35749df9b92046a2eec6e70bb9276e31285a893431894572499d8026008404e45dd8806169c88044718bba11c24b3d0d51851252e76184351d65172e37485ca927f408c742480f830a203a49cd1e906f124560c388eb8dd647aa2cdc1310b350ce626883388fc323ac928425f8dc6097c3f04909993e059e0b3831091fb137434f48f18bf613145d4451f8bfa147a475c60321c1236e7fd818e85b31d8c16c46918b4a1a4244ecbab204921ee80f902507aa4082415c4b70f61209e84d850f21452046864850f21991fa615c8ec08fab1fb487047d385fe)) (q (ReplayFast.packedGroup 6 0x14ec01382f305fe233c17e82f510e21d144874285892214ec013811f0db211e424188e711da237438e88a711c2061c1fc850d0f7e1eac90888d5050a0bcc180874510990a1647081870db20fe414286808e3b120c47682850db211e447384f911ba25541ff82dd0f761c74394495587120e2c331866111b230d4474471d8b6a2382142c387071618943138284892312441a183471101124629d85290c2a120c23c801521ce009c1c28389071612444aa8a43095a119c6aa8115021603b438e8365186a128c5a6829517b2086c86b88d507e2239c47088dd0faa229a521cd2f04d6231c4538a43119d255624882890a7614a430a8483173234bc13889549a5f14ec29485370a6218344408a430c892e660118537070a0e241c584ad08ce03b438e8c35044a2e624aac955023e23b44268d290152171417d88d492ab255469482ff05ea21c448780a90b89255636f897d10d632d417f80a90e46171487081b105ae242a248c53b0a521854241801521ce009c1c4838b092230d469b829506be255486b8d55095a461c697883a9aab0e141c5811708cd25564768821099a461a248c53b0a5218541c2838b092212b44aa80ed08cd12468c3897d11da25cc65a82ff0bfa1d0c24890e09a9b09ac13988ca9a970fe44a9487f8b6a21fa69ec1870d56069c31389049a7709b48c34d3789be2d9a65ac387071618943138cb49a671bdc20485d49a5f04ec52a4d1f870e0e2c480818f128d244e313891298a30e1c1c586250c4e314255dc965031e241a3cac7950f790e9625686eb030e0e943e3877b11ba15649288abb09ce250a2f0c3fd125d02fe2f080be9a3725cc61a892699c71ba413785cc957316c44a647b9877e1ee23a1c6610dbe1a3a186c1750da90a1646a818f11cd02fe05f830d050a1d0c8b04ab385f222aa3f3c12b0649098e55c8ab2842702a410987e719c6098a687c865073e2172685c54f033d342629d802706061d160e287452326084c14a49139226063c4b74d0789621e4a682c5a713dd30de1c4838b186d33ee412884105ee208a4aac71d12aa210267bc4d90421338e0e282928d6f1adc3484ce185c60752667c3890716245c61a8936998b04ec2774cb59216063c4b449818dc61412373ccb512fa1b9c4c04cb58dc21b8c4bd4c9b92160bdc4764c5d926e47cc497495592aa25fa628c823031e20ca5ccc38907162d3425181710d8a1aa24aac4b512f108461c4838b04211c7638e84c1099a25ca38ec83b096620da342c4b102c9136e26d8b668a2f492413d8b9918a2145c65a8489198a1c741c2838b1c8231744aa865d22fe0e1464d8685214131761c2838718b91a161c28c9b0d0a40c415888f88e3b2d9c08a871c998b14ec294861a996b145c23f8c6e99370e1c1c5843521660ed408a8e5898df314429d85290c260e2c1c28c6f182e4632637c53b0a52184c1c28387071604547208c1718bb42dc1da90a28a2f1a9c92783870716145a59fcb3f108931465b38be1898612dc4b94b99a49209ec41d8385070e0e241c5882d09860e3c8449093073e0efc419883708fe128c5b4c6c309191c761c2838b071e2da438e8949128e12dc207909c8e3b0e3c1c28389073e1c744b24b69870a0e1c1c59089210e10cc7554b67825a2d325a8c4cf096e25e24aac385070e416483183b51c6509ee4188167025a2564095891d070a0e244aa895d0136223c258833304f525560b3812b123a492404d895f111e169c19982731fa5059e0b388e48c53240c0c7895482cf059c4b183430c511bb660b90cc8c5314ec29481670c3618a44ae8487182e41fa314c16712c62d344ac8385071212cc13dcbab20f9059e29d852902ce18643534167969a256429d80270dda240c1498ba3123a199413d847f090e255417a833112ba18a40b381aa8ddb1bb429d8027230a491c14a4b3f867e213259cca3d05fe28a255cc3490ac52ace2b1840719c123c619b88f095633a9c78f82bf2101196e32d82bb0d21196e32d8e75054a399232dc2a3057a3c0a03fc18104fe0c8c32d807e94870bfc6944a0d85fe33d2436c4b10996130c506419997c20662423c86d04de211a172c2e500a5236e05185b519c51dfe2a7877e85cb0a24391427f85ca09fa3d9c3d907a23c923cbc52524dd1e0e09686788eff00dc73183928ed302941e547678b7603d239bc54f0ecd1c8e05482688db703ec89041078c72041a0ccc1991e5d193622c864d0911154e2be862a8a5f14bc2938584872b154c1ca46b785520aec15f8e8c8d231a4415382b920211a4675482a11d3117160e282688ae3195449f42d98c5e15c20a4c4d502921c5c16c82488b5b0cd48f6414982420cf40a4459591b643ea2b1c40724d1158613d9006892b14bc293858a82cb0efc332812518fa12543d981650f2e0fb21cdc5d9017a0e6a20bc131082e12920a8c0c101e2042c0a841c3809e078c2b1806d0ed2070a2afc2c918b2078c65b45458dbe048c260820289af12c41df8495874a2e6424a449b8db61a4217bc33b05ed0c3e3c18cd2859b07740ef8e04852f2d9c7a742838936108a106cb3916d1070605f8282837b09b43bf419983322f8480b82a71d6906de29685250b0d063629680ff8a4a1612040c36901fe063403fc62f05d9001e2a9917280070b241b3836906d6346c14b81b71a0e32d42a28d3b1486) (ReplayFast.packedGroup 6 0x1a244024285849e04ec0b5825109e20c441ef8979050a25fc36e87bb0f5e31f44a9428582d6258c4bc847d050a250a128c2510cc611c409d853b0a5205ac1278613004e0e1400a83890716258c128865f094603c460b88f90a1e036c7608ebd079e3ad2188c4d509a2258a128c47107be05ac1c4838b07ce094436186cb094612b419a850f06210f9e1c4838b0d721444251425188e20e241c58251169a12ac36284ad0a1e0cd41ef816b0623175418886d90fca1c7c402868f093617ec4af4311849e0f7c0b589630922254c4c184fb0dc216c43e587190296036c47c425182de0cd409083df04a212b437281830fca1c5c38c87630ee60c441ba827905e60bec17f82ed11a9094619a813b07ce093c1284471849e05ac1c3838b037d0f9e1c2838906ef2eac836905b07a641f2127c377049e08442568c37023a33dc1ef86e503060cd43f28ca30e321dcc1ba82ff11d90dde1278211095a0e2c46f8cf707be20ec37183770a0a1efc3f883df10761b8c0b58387071612240c7868710450dde1fa882c849f322c127840908e10a161c2838b071e0a1484e840f128d0c4e1c78828849f11c437885150b8212b423884c30cca13dc1ef816b070e0e241c586e5049e253c23e83bf18fa25ac5b0878b0c4a429c85c83e70f91093e127893908e1093e25684710826130c127881d116e31f43db87210fc9093e25684710826130c1ef824f18a220b42da89a2849f17a4256847109860f7c0c1833508fa093c4a3879307e624d2127c6e5024a199427b862509261edc3c5877b0ed61f241bb824f062517a62e084ad0986199427b83df02d6257c26b894518fa1e2c12a88bb0b6a1b943e445c1895a130c1ef816b0dc2170426b85e90b62251226bc3df02d60e1c1c584d68bd31ec44a245c187be1b8425684710826130c2e08c510bd21ec441645e98b6220b22e0c335030612b426183df0fca1c5c38c87af0ee631f424985c105f6347a2eec5b10f61130e645847102d6102420988370242095446189590de20f7c26886e5066a080c2ea826d01ea219a238c47112e605ac4ac84c31ede1efc3f883df12e61b8c0b58387071612240c78687120d11c623884b11ede1eec3d78c7d07be05ac4a287a90bba347a238c47102d6257425b85e907e2253449d83bf18fa0e3c91845e987be1b944a686b30b6a095446345dd8dc617747b744d78c4a189c31444718dce05ac2f4847109ae1acc4ac8973106e130c1fa818702420cd4916473b87ea341a38ec387071618943138aba88e317a437383df09ae1acc4b98975030e1c7423889368e3b25d4139809b11291ace35984b107ea0592359c3df02d632d4415895c89af1acc2d8897b12ea061c1fa812509ad17a637383df02d625144a6894f12921ea420184af1a3e14142eec7bf0fe21a1a235c2730bb90f7e23583870bd20e2c1ef8977071206ec361816b09190f7e235897d12a20fd40b5896109860efc7b787bd0f1a25041c783de8bd311ac4be883d030a05ac4b084c307120e2c7b787bd0e3217a42758c3512560ce408f45e988d625f40b5896109861c7441e8f6f0f7a1c640c2821112ee17a408f471d88d625f441e818502d6258426183870716261439d87bb0f5e25443dc8977037f2da40df44f98c323dd20dfc389071612ac0df84a288d705ac4b084f908d51a0622081591d7511ae645840912a20e141c3894108d642141cf847d12d913e61c7894089bb0e241c5923e850b0e141c484b7077e0e3c849416b8a6e14a429d816b0a620a14322848312fa250438e86eb0cfa1efc3d5818708f225b42c584dd12aa233a26ecd0909b90a160b5848312fa250438e86eb0cfa1f1c3bd87bf0f56061c23c896d04520a141bb827104d60a2443888cf0152171426ec9512422243a142c81902d71d140b584830d0211e414284dd12ca1f4c181807d17e203b441984f911cd1f4e29485310b151d160b584830d0211e448289350e8a0fe44a3474585f634f2340c16b08f225a20b5c4830c1605aa1f5c3f9080a253a0b5c681090605ac47682ff0c4a18fc41d416b8d020a1426e87d30bee120c47689731276189437282ff0c861fd43d68799129a146c1cf816b077e0faa340c2850dc6244c33e87bf0fe21d1434088210fa617dc92046818dc6061c31282ff0d011f4e1c2838b01da139c23347458dc619f43e3877b09ba1d143e988e88e8b1b8c33e84b5041223841df87449227137446e8937122613e4414491391ba0e141c580ed09ce119c2fb825f830e0bfc12f47458f761e443df87ab0a360e7c0b583ea8a0f0d1428346dd8dc62efa26ec4dd042113e625a820889230e1c1c5862512250fbe7c48ee704663f2a142c285130a23e417f86e508f225bc312848312fe250c0c38d4b0d010a16142849108f2120c27c86dd07de1d144b68941030e255643f89508e8b11e43128627126a1d1416e87c70ef606ae1a182ff03551d161fc8d1e87df0a142488479090613e41f789550fea1f0c30582dc87df0a142488479090613e436e896d12821c744a885b501460fba38ec3f912a113e64be8969196a1b6427c87450e3a1fb44aac2ff21c11d162da894c8e3b0e241c58729249a198468d4491850a124423c84830e3a1d144aa8cb512d224ec4a690e10fea1fdc3d6877b0a36058c92849558686182c67a474592fa25045af89508e3b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc61a892d0bf6430484a8159886e056475e4213830a059c0b5853b004e14a41c283890716186419e82132122425421c926b1d59084e0b385290a7605ac30c81bf191604941ef825105a6249c46c85ff0426097c313824e84a3059c0c285290a7605ac30c833d04a20e3c16e425184520e241c5837b218211041288eba86f708a41c48435086e094475e433d870a0e241c59093217e10d486242dd804e00740118015111109460ac8a54837f06140b3816b0a7614a412882dd0c3206fa16ec38507120e2c16e850f212610d485f42dd870a0e241c5908f086a42e20dfc389217a143c86241859916059c09283df02d614ec294838507120e2c0df8185091630d467b8613125a17ec20482dd213506160df825102ce0f7c0b5853b0a520e140c28613067617ec40883d5104d0cee4bc83bf12a5061609281bf030a0a12188c4e5191605ac29d85290046005404e861905a50a1649183bf1235094664584ad249106fe0b3816b037e08262568be1042209420dfc12507120e2c1428c35124e08240df42dd871e333a104c38b071230d446f8c370cd62954294853b02d6322c0b3811d024a2094114820909f106fe1c5828502d60e1c0df42d38cda0d547ba4285991604940b5853b0a520a14169891b12920b7427584e90c320c42189c62705f6190a188c6ef0cda35ca16ec3df0dc6059c0b5853b0a520e14188861312a617ec33082dd21450c46092891b1916059c1ef816b0a76009c2948385002a0e2c33686ef0c32238435185ff06ae03c48c642d387be059c1df871d042623a2142c973077e2532128c311099e0944420427b870a0e241c58fdd1fde0f547fe424f870e0e2c48f818f11f5082609283df065e3ae4104421385fe0d42104c8d906aa22020c2c66d030a1bc40b5853b0a521864350418586aa0d5c52a4167824a0f7c0b584d7123a06144b1816712be1b8413d8831041225741098355049e09cc44742138cda14ec013828504e609d4137888f10c2084c45d428585a60e2c1c48c3512b209ec418866d0376223c14285af0b66481c45d42858de21a94287828485a71004499428589ee0e141c4838b1fda3fd47ed848f07aa163a104c16b024a24740c2896302ce257c1ef86e104f60e2c1c48c3512b220c425f820911c909ee09d8357050a09ec45d84e50ec225744a2888f030e16c4235428586ae04ec13d84e512ba12b420185050f761e441c58389186a25646698944849f0e2c1c48c3512b20d540dd888e82cf05ac092891d030a258c336853b0a52059c1aa84f882cf0f7c372816b07160e24092891d186a256444781671062048c25f83450376328c135895d127222ea0b3c16b111e06144b1838b0712049448e8c3512b2135c1ef80230a6e04ac1ab91391746059c1118279095a13942dd895d128a3dbc1df87bf0ebe093c13888610e4606c40e2890305f60b4a127c16b07123f3c19f88e48377048c25f8345040506161ef838902d60e2c092891d186a256412786d9030a0a140dd8831097a0e141c4815d0136223c1a3905b0b9e0f3c836428582d6049448e83df0db214ec294867b0c2606141c58389186a256425e813b09e21bb2127c16b024a247433d838b071230d427481bb8a7614a40b5867b0c260e2c1c48125123a30d44ac84bd182e0a120c2c38b071230d44ac84bd0cf616ac447818512ba13a40dd883106a609ea0ddc1230692328a0c2c5a512be19ec1c58389186a061409d84f1249106162d5888f013620c2092c16b030a06ec0928831049e16ac04d888e849f06ec092816b030a20c418984db12b212f426b83df0db2198c1278c1711ca1a2c40187f105fe190a189c12502d606141ef81bb0db214ec294824f0c26305c4ae84c910620a14189838502ba0cdc82e43138cc60e2416e815d066e41ba16ec4c9079e0f543ca82dc850b0e141c483e6824b049418981bb07be0a1464d412587be093c0c281bb06260cec26d853b0a5205ac309833d099e17ec36c8663070a0e1c1c486250c42188c313871d102604941bd837f0a1e45ac68f433d899e17ec36c858110061fc457582fb120e11f419e890486770c2c67d8820862706ec26783df0bf6061429d852902d6093c309838506760e445b3831321450e4619d81bb07be17ec0c2853b0a5205ac12786130722136c1c283870712143c416831322d50e461c3838b031e05ac244437f87120dfc37c87af0a1e1ff485e83d90d150dfe1ea83cf10210dee1bd8385070e0e2486290a3216e0efc1e28391071e1c941bf433b8376133c1ef85fb0a7614a40b5824f0c260e141c4833b07cf431485183d521990cee1c3838b031e06ec1ef85fb0db214ec294816b049e184c1c284f102ba056483d833b11ce23a419ec4cf0cc60e141c4838b081e12e484f90c10f5e0f543fe868a850b198c0c388f084a312b45b38b5083770614127884102d6258c0dd897f09b62d441278185108206ec4bf84db12f20f7c0b5896312a60efc2488385071209444c192491286143c66e42518dc217720ddc24f030a21040b589630a0606ec2748c6f128506ee281824f030a21040b5838707120e2c5b481ba830b0a1419e8663049e04ec0b5825109e20c4429d85290c260f7c1f381850fca492438f895f100a126a0c2c285067a0f7c36c812102d625740c2872687cf1b641c2838b0bf6432c851868f086e) (ReplayFast.packedGroup 6 0x7bc1fe8945105a134c4a941ef8a7614a430d8015004e03c44ae897f09a620ea0acc53b0a52186c011835f080e33d483b895d0c0225fa03fc06700fe24d449b892f09ba24ca03fc1250712120462e893a80cf0494243801d0b86102a00ec067024a160c00e406780ce0074011812507120e2c477847f090e1214183807d12f6257c03f8c4f16c2260c61a824f09c227ca033c01d0426049200ec1590622019c1878125003a14c40ea91a904da22cc45588b704a2231c0c386eb07f214343df87ab08fe484445f406786360c44033801d02b214c40ea833b003a14c40ea91a904a207bc485833d120107be1b781b303dd0dbe46388b7067b0fe416e41ef83de0cf446341ef80460de43ba873d03dd0cf60118125129a2ff43a4875f23e211fc4b4433b8046049447f91a9125e22cc05185b50366095c3a487470ebe1dc48f8877d126a11ec49d431b927a049418d848712f50c6e1f582dc837f008c0928385070e197470d81bf1c390c4600e81590a62075443788512352212442c885d0b6a049423f848710ca1e3c4354067803a056429881d5024a11fc243806710de2164428886510d646a442e8849061716d43c742dd80460b52033c159061e019c32e812480cf007429881d5070e019c011838505ba0c2c0f18a04861f14c429485888617008c1c283871eba0ed47ad42dd803a14c40ea91a910b223fc0de88b285ab1bac5e54297848a0c6a13dc023070a0e1c81483b9206d08260c3887e837f0ecc7104159837e04943178305230a0b641c3838b031e008c29d8027090e121410491ad0b7609ec49d8933052a23741858c4f02b2250c6b282ce84f7049416c8209235a12142438305230a09ec05485bb004614ec013838507160a5416a920d041a0b7213dc125090a009c00a80f1024a0c1408a807f041212142439185070e0e2c0c780230a76009c2948385002a0a540d6827b05aa1d6c16e8435052e3f0216ec02312ba251444789af11c90b5632a8124852f008c1c283872052386c78381e91a1d09ee09d802706a649ac28b41bf837e04941828023024a0e141c58485022a257c32a820c849f008c1f58cf4837f04948c28305070e0e2c0c7853b004e0e24242893d00fe2d8461a829480ff008c1c28387071640e481783b51c45008e1278125090e008c4bd8ab90dd212144ae847f12d201fc0df85290a6206142e682d512e6103c14b827a85ab1f8c3bd87db0fae0494243802312f601fc1c4838b186a249c2d6883b16ce1384256897f066e126a14bc07d0b11093e3758023024a11fc03f81bf07d619f43e087dd049e25ac8e88946849f0494242807f037e0e141c3838b049e251414b8a09022a15c214bc0231b8a0492127c07f037e008c1f58125090e0e1c1cf840b1fc9008e10481250046121404d8655049e218417e88e4849f0494242807f004e0e141c590d1127d008e14b802304a2093a14bc02305ba0b5414b42dd830e01fc8f181be85ab008c1a2833f06660b5417c8b3e85ab236416a838b071230d41b3802300fe049423f88d511ce208447482d901f644e40958485235a096c0c088e5081e34aa16ac02305aa0b7443a82fd11f10b760c3807f037e0d1c475918707f2131426684b3105a251469b894885ab008c14bc84505fa2202127c86b05fa23b2011c251004606fc092820912f611fc2fa81870dd625ac12788ca84f701fc0df8385070e0e2c7078fe7076a3f72011c5c304a214ec29485370a6209ec30685f5030e008a142c5b3061e172a13dc07d00fe06fc1c283871a090946243812480ff0dc41b781bf024a094403f847f090e09ec432885d10d621fc424427b84a201fc8d6812505b209b4559407f84a214a42988589024a46a429f91850c5e14c436d85bb239211fc054836b06da14ec0138529002a0e1c0d68295239601fc18a8d7b198635c40f382391b5509461b8836f037e0494128847f00fa121c2c1864f050a119405480b707e209ec139888505ea220213dc27b129d0a1609285831a9a008a13dc90d12f61ddc4b5425180fa09440928487015202dc2c1840a84a30494242838b08fe0bcc1b681bf0a76009c00a83870712094445388bf11760bd4455918517e20a540788c3506a6230c16a88b684a30494243847f06e20dbc0df826f041225ec4b5824f90fe253a104c583024906fe0df81250412084c09284871276061c242893308fe1784475827b126a0e2c2078159126e39ec19b882911be250a109c5831279082609281bf00fa121c104893d04de36e44594209824a160c0dfc85905fa23720c2c3fb080a2532011c53b004e007429480230a6e14c400a88890c1a226c43c84050dd616cc28691cf19c505ae166829682cf18bc1774159926a103c6674125824a0e241c5818502b2122c61a891b07e6333a0acc1671916061429d852902d6082430981bf24920f7c1c4838b09e2084c127825102b24302128c389071610d4340424f870a0e2484a85fb12a60fcc4a14213841205ac0b381850a7614a430983df070a0f3c1e8833b0bf64292104c1850c16084c0b3838f0412049418889168427084c0c283f10412322c3778125070a0e241888939115e3f642ea826d0ece2152109ccf70412049418882848413322c92481bf8c1606160b3816b037e08240df818502ce04941ef816b0a7614a41c283890716084c309833d09d2)) (q (ReplayFast.packedGroup 6 0x548a6438d802a199a1c5c01521c90e2600a90e2820b00540824029802a00a21c3c0150a810c360b9830c870b14ac299858a866f0cdc423437f865e196a166c1db05990dee33588fc869f021c1a743799976004a1b9c0371a150a0e2f7828286e3314c2af41318b761712038c13100e10dbe66580f0852f021c14b4359871a2d521a9cb1b12cd0d3e27a8d66867b0bfc31f428589a227aa129c6e50d0d019e7658ee703ca3762010caf11ddd004e0788195067a004c1428191032a092403382530a7200841e584e1067a03c40c98195111a224c1df8f9f1ec609347e74285847e4912009c253032e0654033919b069e004c1f8841306a5004e0788197032a019c8cd834f125209bc19e82530a56008429c801306b2249427283cb12321d542708bab050a24821acc0f1032e0654033919b069e24a413785b304a60cf40c38b770b4e026c443434f832e0654033919b067a094c07880210a72201c04d892507960d6444384e104d62484258834e86b324941fa891886a724a42018924867b0cf40cb819500ce466c5ba8887067e235a19ec191032a0ccc198824910f90cee29585330b110cde13680f084a72dd44ce423f84d603c2033c06701e206440ca826b13d9052619882f50ac1019e0cb819516ea2284033823f06920c94095881680cf019c5ba8337060e14f4295887d0c2a0524129433780ce064c0c8807d03fd094e0788193032a094a0a4c14901e2065c0c88193032a43641548edb049a3b3a129cfd51ed209347d2414981e2065c0c981951f2a3eec1268f5880cf06440ca824901e2052413680670a7a065c0c8852b0a72064c29981951142221c11f86df1ea234647748f8b0366094c0ee888306e6041c3b88891249a189416c86448293019c439884310a6064404d88150306052218dc12d17c9019e0338873063624440cb8195064a04ac41f80f1036609b40c98f51068223d2033c197032a0c940958067066e0d0c40f43378692019e0c88067032e0654192812b04920cda19cc48309e10cde0788ccb1126151440b431b832e064c0ca8327064a1b0c2e340f1878603c2187c84b05f2234a16ecc0506b50a7677f8f0d053a39ba13dc27b12e220e425d895a84f709ec41a84af105d09ee25a84c712ad08fe19b8886828f064429581930a661624090c65d03fd03c60788877024223242d38273028e065c0c8899d02ae3a247798fbd054e228a090c23f028e0484078899d02ba4924462827b061e156213dc14701e226740ae9249118a008429c84c90962234446083cb09c108fe0a380f107e226740ae823f118a0fd445a4147824203c443b8191032a27b40a3825184562a420a3c191032a048e37d8f1e824303c443b833f114503c65ba809b024600540a38121118a492404d881b0a7a065c01281910a5614e4299801309c61a7426c88b901e243a445188c1079a10a445a80db03320efc75e84351d750486128809b10361bac18d88d104f622b4451812105ba2bda18dc09b0cf6048e468881b11460d7c09180671181094604d881b028e12b426592491189051e0a3809b1035051e0c188c90dd2228c1a082dd06ea1de43e1814701b622e424188c52382228c0a380db1172120c26588c4828f051c13d8251115909ee0cb819506aa466a128c8a30682060c46486e905ba0dd43bc871f234a132c46288a30682060c46486e905ba0dd43bc871f0672120c45c414784f6234404d881b03060d24451833b0ef21dc438f87630246230403388ad06be1f1419e80d505560942091c18306761dcc3eb87790e3e1dd43af82dd0692064c09184c10cc20c6c8b28147119a0aac16c847f11522b6445e433d8692060c0908142861f228c16ec19305fe0bd446682d9115109ee46482dd0a7a14ac30a861b061e09ea18dc4c10e850c3e46888a3068617dc0c3830f10360c6c456866306761dcc3eb84c922c50cee1a181970326454c17982f5232622a218dc197032a0d4c3f3430f91a2228c1a184cd17b90b7646482dd061e206c451831b118a22c40c98405141a233416c86b111510c6e29e852b090e487a188c40323410c3e1ac8b7485bb065c0ca832f233622b419888a284f712044624251832e06443488f2080cf04dc033424f802a024c9124213802a084c03a92168427005405b80a7242d084600a926501ee03e490b41ef802a01f43fd41bf8ad607d48bc418588de46aa0acc329064a167c6034125985a27f42608c2680ff005433886751861019e0cb81950cee0cb2013c4ab094a19ac279402380460d0c1a08a1080472f341a489d0803b2a5c4c98703153900560928487003a0054476401d803a008c13a806680470074281860b002a170c0118125109a009c183807d08163882013c015003a2374281860b0b86102c0134067803a008c31685e105b90056092801500ce121c0c2801c80cf019c00a8027037e008c092811502321954632924a804f008c09283850cba09ec1da902c802b056400a807f0a76009c1c58389186a0a5424584ad003a008c0928935199e094449d85e1084e1efc3af8693230a23fa03fc125090e24ec00a801d004601fc2f083a480ff0564033801d126a24dc499840f0bc2008c092838b0cba411a00ac159002a01fa0acc47f024900560338125090a0e2c1c484a30d7214541088b67186a007429d80270a520054078861b02b2) (ReplayFast.packedGroup 6 0x10b422c844b03d2451406f8d8c8017197408b851d00d60f5c28c84fd0a02002c1da84891942112c6ce8d2103d20392005c54f00de197428e806b09fa1404005804f022e1224650842d0e2901be2a7806b154a07a432e85df00d60f5c28c84fd0a02045c2448c8d085a112c037871482ff177c1eb851908c202ec0358c731b0a333428e8d9b1a46013c1da819b047236b20bac67f0c11056e0bd815b01aa046a0adc0bb197e31a41eb851909fa140464a845b09120f5c28c8c95084a3594017806b0c7a195428e845d1ad6356c6ab85d9076a2d6205dc0bb05460f5c28c845b230102ee0bf80bb008a15540d691990b06151405b40bb85464602037c0bb017a16541ea8dbc80d7056c0ba806b048e2e2a035c15b022e056c32e81b5092e01bc6418cdf0872114c1ce82a502b60f5c28c84fd0d9a123422b81190b4a331c62d854b009e0ed41c987810e1a01aa037c453036a125c0ad82ab057e153408c84630532169410b804f076a10d41c987810e1a158403742ab82b60aac231c3d70a32115c27e85010cba1222155c1b508a60e74152815b042e462c2a78119053216c40279109036a0aaa229c4630a3a114a231c51d1991114e0da8ca1057e368a14cc1b518fe0afc62b4217836a366415f8c9c836b05d40da815a82eb05d41eb851908b205d432b815a82eb05d410b8cdf1afe0ae414c42ab83d234c214cc2ab1961085e14c817519860afc10b42ab822e056a14cc17505760af414c42a587ae14642068451084a125a151c1f9054315543c2424188b249b20bac55502b607e43c2415b8482056c363817b02ea1b3469a85811ad60a8c6a982bb057a32fc64a8555246a169c17782a117690a8e0ad84f9197e090469a85811ad60afc64a80c507ae146422d926a8543090c195424185560a8c150815b054a114c27682411929114e2318cb08557056c22982ab09ba354c6bf84ed87ae146422c865689bb114c26e815b055635ac1eb84ed0a31137622984f909b906d61eb81b50a31137606a827907ae137428c445384f2056c1eb8519042e114c64a84f909bb06d42af445382b6114c26e8cbf09f315548af44dd88a6137414c44639ad6137466f445387ae1464229815b0552045c6b5429982b6158a10bcc9902b6045c6a9415b85e6056c632817b0236085c120c3d70a32118c27e84ff0ed9085e0ad8555048206c42d685b305320a7c158915f05e60114366817b05de31940c886c702ea085c69c429985e6056c2aa85b3008a16b4366817b048206c41778c6503221b1c0ba915f1afe0a646a78217818a2ed419582170052147427c45b385e605ec0ad8c65023516c663f8d99076a368a2d6c2f302f6056c2aa8c6519dd09060ad8555048206a491a81f119fa0adc643424182b60f5c28c85ad056e0a7c15882410b4e339c6558cec84831554368817f190e32640f8856b048206b4354800f03a516b60ad85550da205fc67e85a703e215ac65881ad055e003c6bf87b503a5056e1eb851909fa13fc2c085ad0b62337c1588cc302b61c422d8c5810b5a0ad41568d7f07ae14640ad87388b030f5c28c84590b0113b634e84fd09fe11640ae84ec8b5b16b466f82b7190516b615982b5196116ae0fa8485232d169e2aa81f1228d16962d280350062315a2d2cc9d005a31c22b0c1e91919125e27f85010abe125c2b08ca88b2b140427f8d3f092e369a2c7c4850611160632a91988ae3175c2ec85db22ee351a2b1cc83022e32fa2b0cdc1057e33522afc55f1962320c1548c908abf1f646a782a719bd154e13789b88a8b13f420544c189822f7a2a0caab0bfa2aa21ebc5df07320f5c6d683d31b290f5e1ee83d71b0914fe2bf83a50ba914ee26c85148a6f13242ac44dd8aaa1372298c1370cee113419480910a53444c61a44c193ae13045eb4517832e064c181919286f31ae437783788a0b065c0c99193110513e60bd817f00c901860308c80812302442d0822286af04ac1ab815e89ef3c841558ef889eb0cb40c0825b2371137e049809707110c6e26f831a89bb07e48a344db8a6615ac2b480650051135e2be807f091e04e2263c175121112d61bd81388187045c06141438a920622061c03f010a030c0a7807d043610242c1857902ea05cc0b8816f083600a425a81b103e2072c0e38142898719ac35044bb944212e44f342598b6a09620a1c14f02ea05cc0b8803f194e116c22f847907e2053c08e803f01aa12ec0c184c302861c6c38b87190f561e443de923d098a134c2638bef0d5e30aa269cbf30d5e30ea263d211073e2e9c5ad44c5988e1abc5fc44c3865e0d241a086a7176e2f045a78bd50faa2e6a25dc3f1010a130c25d832f19d61a9c2b1831f1dee27344e989d7136a272418589ce8987280451089c71416285c104c6eb041112ee25c89c9141a279a25cc6e504a60bec31382d6896b01941d58479194d12ce0428a68895f16546e38508893715ac0c985510ca6192c2f2859f070d124e3d087ee89230bfc3f04015802a154a247c0150cdd122e00a8630826b005409a4265802a0992240c01524b111ee00a8ba888e300545e3446f802a18aa235c0150ff5119600a85f880f7005403d4427802a23ca209c0150ffd101e00a8c8e87fb00549004129802a04a21f5c01524090f9e00a922487bf005477a43cd802a44721e2c015242d0e9600a91948723))) (q (q (ReplayFast.packedGroup 6 0xecc832405f806208e411b822b1f460f9412e80a906d6153c15f8e3523ba0b3c832804f221210b4128803f02b6017c0a742518a9e3a9c1288cd7075d0b3e2b5825d01520dac02e806302b609441678c42857f0974054808706d600e402b826502b6032c7539079057e079c08c9024875f0b3c2a88c0920490ea601f815b0966016a15fc4370e6e0464159902484a30ebc753422fa04e0afc74d422d815245e4132812f0821087e14683868387137483b406da0be38c41da905680a311bc0704031845e014412882290a3a08b411d8ee319b202446b38c07010e087c79e859f01c6165429685250b1607f46f48031076a0ee479a85811e8500c629685250b1607f46f4803118123b5402681d90a6a336403687050dfa16742e980df02563cd40e183a9058a11a431d412b9fe604ac005459d879e3d0a2cac3991e5916061d585d308e6037a117c05104a208a4117822d04763b8c66c8580845f0144128822919823c7c1178edb0b03359c603852d0a4a167c07185848a3b01441148f1f045e3b6c603852501223c5c8d8851c825704ac8db43d3845a08ec771427184e22922028c251045208dc11582391f4635e40488d67180e021c836852d0a4a14d42cf821f01c630242c585851ece07640fe8e35009a01441cc85d320b6037c1e983b520ca11cc1d543d38a9e2a94884842d07a649b483e8d0d1561014611b82391c6a41d402883b907cb0e6482d4051846e08e483a8e35009a00bc1158fa30452301c296809120da01b438286fd00a22b8483242e185c2074c1b6c175236d0946114836d04a202441f285219e2e3c7c1cc851d87aa3c4a1f2c22904a202441b685210a3a08e41f28e3520da16040ff839920b6153c6e39065009e0ed48848cd707a610b47538d0d20f916061148c070b3e359c2ad82ab18450f9611c822904a202441b68521180e02d4836852d20ea340483283e500fa292215bc2b71e41157e60380870a5a157c10f4571882206d2128c36d02460db412845638276075a2b0c10f00d5157e009802903ae04bc14381588abb003c01f8bf103ad0db61b6851d8a3a08dc11d8f0e8a9b0314014454584d62622290c51d03ce07840f68ecf0176377a28ecf050472409228ccc2f15ad0c868618321158d140635d86cb0ba913fe15982b71e89059e0b382ef0ace161227ec9f11fd113de7848f5d03b63f0a27acf0d1f8e076c7af44ed83c2079c768402181b2008226ec2bf1d49135e5658ad507f22b32253c17b0525126e40582d90ace162a00dc0190036005c2bb84d6892f0b64208858b0ace0a92231c323044911865958b0b162e2b1459b830b15dd01fe1b3807f00dd115e22b82b305363a5222bce9f054e402a229c13308a304bc0144431901a27ec7f883cf1fc110be5708a08884b04a4057806a88230da407d806a87af187c6cf432799720c9a1e6c0a900d50f2e35b84f71cd1016e02f805b00d50ebe8408ab108821cda0a7c18b029e01aa1cdc39b075e3b1421d8eb0875f10bc2188eb48737252c763427f816603ec182918500d6109c040827f0252023409c439187960f242ce84a6865704dc195832921da17cc61a43838ba601ba1bed0df14ae0c8617d811e800b001427a4061800a0182167c00509350b1e0028c1c84ff001413f4151800a0542155c00521e108160028204854b00141904081800a0202151c005181d0a660028bfa842f0014609420f800a1042105c0050bd507ee00285e482db00140b641b5800a30920cdc0051865062e0028ca68303001463d417f800a0b3a0bdc0050be105d600291b482b700141e640cb800a032a09fc0050cd104ee002917481c700148a540e1800a0e4206fc0052231030600280c080df001436a406b800a060201bc005012e024c1c4809b06d602a40c091b50902071c2de4035800a17ac105403394fa291c5428a750e762a0a005c00500c20eba002c037000a0f641e785df1b590016037800b000a00cc65240058016001407082290076334408c8d6103ce349a019c3d70a32037c225800b1b6602f42168037006a00140708229007633442c08db700d60e0c33d803281bf002c06f40e1801601bc65283d70a32037c2258db3017a00142c08db70bb200dc220854b006a0df403584ff090a1f7c0708cd10e1e15540fd879d0b56308c2c5820f19e60f1c2ae818b0a42369206fc03700de329400281190b0236dc220854b006a3584035817b0d9a466431e839b1b66183c6a182ed0ae218140df82c719e500ce01b854f00d60f5c28c84fd09fe331401940bb80ae07d48fd4037806e00141eb851908ae05a201bc5df1b0a365400583d11b11002e05a8005800a0bcc0bd806f0235001605d806b07ae146427e84ff08c2002c62d8c710a9e00dc0378c5701be001422c844b18fe31dc05e813b0e661cc438987cd02ea038a09dc00b07ae14640378c57000a112c63b80bd08b231fc2ec846118e2037c05d8c5b006e153c035813f0c0e0f5c28c80bb18b613f427f867b09de05740ad8c6c800b0f5c28c846118e201bc62b80df0176316c03584fd09fe13ac09d815d18da0014399813f02b708dc631400580d61c4c00240df87ae1464220843718fe114463b400b8176056c005817e80df0f5c3ab851880170f5c28c84610016331c1ea8cda8017197408b83d70a32118403584fd0a02002c64e84891a3a) (ReplayFast.packedGroup 6 0x343c341d586d647248d485bb052e021c2b591b703aa0f042e9806f03360b9c6118daf0a410f062d0910681e70424114836f035200541cc826b01e50d86057856085b701fc070836084d7024c0ab8097001208ae2358389084903ce0848c5507322944114836f002a0b6c2e885d301e615f42bb84850c9e0f0403f836101c20e3c00140f3821208a416d80b503523154528840919ca09c41f88015065e31d461186e3180e08ac2b981ed0a8a061c28687bf0f7a1eac38c80f302360354265814a81e703cc07e851b04d6293216dc10918aa294411481a905b61bcc24385d519ca359c1c9c27107f2036216dc10918aa294411481a90512308c6998c0719ca0ffc06c42bf87fa0fac05b42738a96153c51d8f4c83e3154434a8298833315440fd8614830b155491a4109802a08a40cc8185021200fc0ab835b06ce16920c2c19903e608a418382890e4607e417981f100fa04440c28239873200220c2c015030a054c0c083990a423fcc1c99104830b147400a832f04520d940c2818d180e0afc06d8589090616ac11c823f87e233d211cc229031a301c15f802101b608e455b8588833301f400a819909f207fc0d882c902ae00fc114810b0b4906660f8823f00fa076400a92230826499405b817901fa0e6420c84f903fe06c40e48dc5002a08a41b2835b0cda488c05b8bf717e20a242c291e10a86149c2a883150c7601bc2898489085a09cc0b0c2db0332058428f8dca84e70054197811f097209cc5cb451f85b606641da8160883349940bc807d17e2460c00a81b5043b325c8af81fe836b15ac0da41f18452160c144807d0afe15e400a832f1a6608741b580a923920f0c01b91a90262017405b8297036207c40f981c707e20e642e9806f02b643b430f918313be1d4c09f81fb041605ec23384ab095a12ec20c8c2b17620cf44fe44bb865e106425d8183098a134c1cf82db023e12e45ca44199a521bac20c91d50a3e0bfc3588bfe8a3f047c25c8b928833106417f82f513d1106608f84b9139108761148583051234cc03e857f0af2005420c821d07e20e642e980b1082a0bcc08b8009040a054c4ce835b01be187c00a832f04d633d45c389c3067a2d2220ac1ff036215741648f310ae1087620c82290b060a24699807d0afe15e400a85d5189a08ec05b821b0f4e2b84377820f09320bcc181811706f20d941ae815d012e0e641f5821d0a6a301c909421d845200541ae8289070e18542d88327082a08741358b7316e22db45b5851f1685087610e87f904d62d122d8c31522260e442d144998932488a20cc57f083104fe1c3863b027e0d8e06f83628b5b0e1c31d813f01be0d72259c03f096510668af8014880b0a5c04386ad05550e4e10e83f3080216b211cc5ab220a10142d840df86ce01bc06f8418843b09f411c8e9083af122c31c81d7043a4722016c389005904a605780390252024c1c945b187f216b61358b7a8b5709cc6df45a78cee43fa115c5a71f3a08ac78745a7847233e22d2c20f0139168637783648b3b0a240bf4595943e270c26a8b8880c301841d8413b852e0c6409d41398a42083c09c413b827606d22c4c27304d62e020c2c273030916061ad80a1052630122b9c701047240621e9c69707a51486058806a8a3b09cc5a544dd80c20eb2240c4f309de112c61a424b849603c40a9809704b511be2dd824b01e20dac379846f00dd10f621e839a88d30e6c220918c883319c41c341018202106424444378416119a1f2ca1f1a510f8e065916c87a71a6c03743af8c6e18cc1c34393871201aa15fc3e30e990976065846680db01b412e8e2d076638aa12ec3b70772414a00ac229002a06be2aa81ae84b70dac1c483cc820b174c058806f013a18ec0828174847705f405b418584d62712090c10b00d502f67cc8f97079e3e6a031c57319c1017e27784f3091e31e2018c1b1059201ac1c581b4805b04bc035401580c608a401880a9002a09a40068289235202d4090401580c602d4018805f005a017400a80bd0476377c78a8399076a3c4a05ec0b51bd23cd41cc83b51e59005605e90ed00be1484114803100c602a405e802d21da0974043805f002608ec2b583990ba6061412d8097046e27940bf821d0cda00543508551232d096e1b5809d04a2016c0aa8f4884a30754240838b00d500b603180b500be00b41288ddf07323c4c1da82be84a300b403180b500be08ec6f483991e5a0ed4128407b82b6460a016c063016a00c405480bd00be0dac1cc90f503b2071c0ad807b04b6377c78f8f13005a151c000870d07aa0f743c08f171e3a0e4c2d08ce9086e3c6a12dc05f047643d40c2c1f31a25018e018825b030a02f40438229015246a42de8269001a16fc031858884b702f4018825d030a00e4043822904b6300c2b581f5045a0b3e611822484b7061401880bd010e00e412e826504b606fc644830501010afe6e38f1484a3371c79a412182421e1a11bc347068a280a0c2d1330061048e0aa806a817b017c1e9812280f7017c739823b1cd101de27f8e6e80bf00c41148237045608e47d180870152017c8d48269195a003414487870242018e3628013007201dc03d84650651017e11c823704563e8c018805f07ca02a41b5854f04a238d48ee83b520ca01740318185173e056c83c90251d4e02f421b82b322b9094605a907500b2)) (q (ReplayFast.packedGroup 6 0xb4014428f95162a14266898e84d7114c2b04265867e0d1c4ee423d86660d144e5423794e2293c54f8a8f046b0fcc3ea4233954612fc4cb423183f6184a116c5bb0add088e23280290196101a110ceef1ea607747e3420b86ce01aa082d0df020900d601a8de883af00fc0c541a1805e068201ac0351c05010e0218efd249104fe09f8dd7046a377a09fc233047a37f201ac2311c69001e00386f3006a04fa09dcb411ee504a61ac8e4281130f3453340419eda0f547bd40078732010411481a9000a001c0948ef2809b46dc1d84007800e082c8e480410ad600d45334007811204a41058007008208a40d48495000a04ec7ab854f155a01340ef8a89221210b42ff926d200902261058229008206a40eb820b011104a611480410352082c09483d9027504a61058041045206a401a8020800f010401a82290352082c094800682b33ea479382332131001e002802103ae0edc1dc84fd000e04ee002813a8253082c01e8089845201040d48159000a00d401c8385025202740448430841701046118229006a021c6038a5f0b7646a42b59133040700e411641b5922a2a12079cbb11a762d0a01ac041045206a405a80350de600142e883990aee082c4f68159040606d432a864f0cba03cc049809702ae05744ff8485126211aa105c229006a174403f42039fe61d04005407f8c9e1bcc0ca855b00fe0aac2cf8a5e82df298452b8a4114ca0c2c52e40cf81f60da431c818f054601bc067816f08f211dc2508428820b0df4031c301023d00d60208229035202d420480410ba6174403191c900690366049809702a6036201ac159000a27b41cc80b107e208a4082841101f6047479884b302a6003c08d835b1fe647ec1798137036a131c24b80350912154423382d5095a04c66158bb1074627f2082c00513da308c897838504520c24098826b020a46dc7f940638082308c2e885d3016208a42ad8c0714be46a41d48203039a10445f8806306460c32101c56b181a44841b6413b82763f820facb91151614dc54241d7800a2c1a0dac00509fa27bc09d83b5160505660028cff1a5a08cc65b412b8ace18ea082c00509fa2e444f7813b07aa0ed47054091811a0894111812f0b76099202ec47301bd01060208583036a07cc8d4857f00ba001411489ed1ace024408285d50dde04ac44591b1020a001403e8579085d04ae7e88fd307a23f3a082c229036a07cc8d4805d000a27b40488c070b3e14d46b38d3324ce021c2ad857900fa0e6409581f504060c0c2e98013045204140088097046e1a94350829302b204dc3e841b580fa15fc0ff805d000a08a44f680870d5a075c2ea86ef041606d40e581c50abe025c02182371b8e28220dac21b03620b2489981b484173f447e991b107b23f320ebc22900fa07fc02e800513da06c416480b107522fc403e839903fe371c002805d13da43b411481b1059207d410185d3010e1ab42bc857f0026222c23d86a500de1a842f186190c76139c8db81d713c9080e00289ef047a376477683b51dd507d67e98fcf07aa3f320e4c00519fe08c465b41b7800a3bbc1188f9080bb160c020805c82f730ac5f789e313f905ce6248c3b182a1e4c5c3405d80fa05ec05b823b0f4e083c626821b02e615e42bf805d045204fc35e849906060d941bc835d02ba025c00a85b1064d05ee0b9857900fa01748e48229016210546b1836502a608120b9c6ef027e1bbc2bc857f00fa01748e4832f03b2001411483f1081202c42e88399082a0bcc181817b023a05cc0618153133a46dc050835b036e3fcc147817f0b4e44ec2d1838703f6082c59d8f85127e12b40b0811f19ea1b9410189d682f708a40bd8157001208120bdc35b0b020d9c0bd8c0480830104114857f21cd049650f8124827f0e6400285d50b6e44bc218413b800a27d2098c00507dd017609d91a903e604ec8d481f5052e071c0e481b1015204c42dd893906d606540ec8005045215fc8d38037016e056c1f891b100ba174c876926513be460c03780fd04a2112c216813f095a1934255817b1676058425d8baf139a141c5d8413b845202440ca80050ab6359c60392670a5a149429a831902760c0c11083990861088605885d30ea616b209dc07d09f2499c18a83190ab615e42bf81ff02761aec2e987a705da06d209dc221032a359c93383190baa037c29082e7027501de03b84ff056a3b0216dc3af05d90b3e245848c84e32c9c1dc8b27076e42347558439210d09a68c18bf10369040608080d284a311e431d81fb086d06de2bf85790d8611ec1b14109836a07fa06cc3890a4100561c3921307d500360f481e31da5001600682290212005406c8a510cba0dac14481b705ca478452f856b21de0a5c18c8315000903660068109002a08a406c836b015247242dd8217010e094418c82ce81b30424114836f001a06a400a82db0de6121c3288c5519ca09c41fc80d900fe499c134835a81b308a42e88d6701b10b6e00682f30452042400a832f051234cc6728271015a3152134c10904520dbc0498097071200540a9815703520e6462a80090a420e4a128c36b23c20a5c07141d5a32e47da079c5770afa267416d400d81e602a41b5810904520dbc00a81d50126054c04b825104d246a400642518ad6016c12841d581e602a41b58109045200540ea858d001a09a420291e0801b) (ReplayFast.packedGroup 6 0x36c20483f12352001c0418abf15d22b5459a8b110dca16d40aa89ad07b61dd43bc87ab0fe21e6402a8b25062617fc23c8b1c82ab001c8d48409157e2c442da80a3166a0fc412987f50f320fb466983bd09c22cb2041c3f1010633d491e832f0f7e1fc4090c01308f60d8c015408387e21bbc8d4800715862c5408f8083136202b491e832f0f76449c59840db96122b2c5828adf0c4e020c1a889a515fe139c07683570c9101361798a2714520c245188a2f1472028c2da81a28087027437791a905e6001c0b6804d060601f42bc80db2492120c23e853b09ca010c256899d08f60484050821b0476001c0aa8379085e0ccc144832f06820cd42538329159105561b7815482432bb45848ac3162a08d459440db809a01f42bc809d02da1bbc00380db160a0e6421782890ba9036e026807d0afe15e404e80b7014e3fcc181816d0dde0bcc003818701b6069c0908b2f19ea2f4c355832f06620a2430f86270026037c56e41a7971646a40038aed15862c5408f830b16520fe4179800707323a4408b8479015a0ae42228b2081b7061c0038b0915962b7c3138b2f06a2069c57f8479160101360b6809d23520bcc0078007144e28a41848a31145e0da405185b5034628e4924848308fa139408b8a331b5601344c380db07e63ada0d1ca3d015a1d641fc8331146a2f4c51686390b3905b68d4800f000e121c081c305060e28e45158a27145e28c4185847f14690276179809d020601fc1818007081246a41f8816d15aa2cdc59a8ae905ee2bd455f8b110c4e2c143ea8491164a060c07e89ad016205d20b6c16d15de2cf456d84610c4e0d4423c8b2282db33d491e832f0686155c3dd8aaf159a14c43c88d4082d72c2c5f1853680ff10240078007145228fc51c834300fd040e04e91a905e6001c06b81fd03f20c0c2bc80b70476086c3d3800b014e040c924848308fa010c0d18e5f02d606f4504416b96122b7c5658be318361b941ac862705ae417471b8f210a9e0622081c0670dca040c44b8abf15d22cdc56a8b051622189c2fe834309f616d432087f50fda1fdc3d6875d0e521dec330837507b62cb40b189ad0a36327c12783a3164a09e420e80d28207040c0c3812101562bbc58b862707f21aaa090cac709ae4442081cb0915be2c2c56586e50c4e17f430181aa81af0274179800f000e28a451f8309147a17f41b48343015628e4924847d1cbe36ac02681a320cd02ae2fe83e103550276179800f000e121c1838a29147e0d0c003800f147228fc597853680ff0fc429b40679612047c59e834305c900ee18c8ad4801f076401d807f03520c54033856b001e2fc425980898db6016c1e681d280cf00ec03f81d903520c540338007010e0be4162850501f60bbc5f885090d761b0c365816d1a66040c244820f07bd021e0598ee71bba078c766407f80ce00ec0ec807f036215ac87782c9001e0b8c8cb84951846154400b85d30ba201bc04491c90152085c0438462811306c4164856b23f6029c02d82e1236e0d2c3c1401783620b2410d8088801f019c0ec8c0d03a2003c00b80a723920274055919680ff0bcc01d81d9000e46a403f836901f606a40b583f10812174c2e880b10732148424b82a50966131c2a886c305be05b4090851f15aa035c16a416b85e600ec05b80a71fe607640338c23092a06a48d4800707321da40b5848324da066c0dec2891a65066e5048b0915fa2b2c1d88afe82d72cbc89881211d22076c0f48df4802b00540cb832c82432c1455a826d05a90386259812080ff0764184806783b2019c2bb807f0b761f3a03fc0e100fe4722070c57700ce06c4164803b03b21b6c32e811b23f612cc02d40678076076403381a906e1019e01d81d9000e197405981a901c2053403340e183b200ec32e81a9000e0b641e085770afa121c0598b7f090a193c155913d091e142c1f480e109d102ce0b582cd03d2079c6f740918ada0f7a01dc07900ea076401d80b30176308c60691c90152024420840b383b200ec116925300f201d437985770176303436d91c9079a066c2cf8090807700ec1e48007023202cc1b482c905f234540ed8cbc816701d41e48ff3007646a400380b3037a0be427b837d016a0882059c10f03b20f241c2849500f201d417782e90a0202cc035826b019a0a521bec03d06fa0ecc1f7cf0703b63d6a1e4c007090e0f242e8803b0cba2cbc11041bd95be06f455a43c9816a32ca047c08f07910f0607881bd1105088627a84ed04410d2e007805b06963cc435343b18bfe3faa1d7c17f04490ea65f385208747024c04b8028801b00346fb81db1bcd0e4e7e88fa120d23d9478c90770d1a3a921bec03d00b23f041d98fc28157148c29280ab224205d41124379934e267c4d489ab0bfe103c1c7802b0926110a1b7c9a506822b2a1b6c1fb24d9018e17e806286c717dc7ba435d88e219547ba406186860d044d9404da49215a4026806086b3191c01586250bfa2caa172cb15015a2cd20aacb0905ca1894580404d82aa0132199c1830b521abc4d04327825e0ff218ccadb0e06267a16ec2dd06c90c56164831503ca077462c4301876e3c8a17cc30105f22bb2135c36704d5070671f81c11c290c561648c6703be32f2173cac317fa2c52172cb090c2226920d9c1b3097100e620f8038852f33d458240398aea47dc1d5402d8072)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0ec800f073207e4122805d01360d7c005804d0cba05ac0888117065e07cc8d4816d08f20484051818309a613141cf814307e6040a0a1c5d30ba214840cc83170a3d040e74890af1c92050c7bb40a393ce281c05189c3142a0fcc081416d83f2046400783990cba026c02682f30c2e05b428f9113062e12342908500801730fc2398ae10016063e2e985d1063a0c320b5c16b1761061e5388aab14ca2aa417b8a7880e730b45b68a8513fa1b7c26a807282db2e545ef8591023d05ae6168bef185627f43138183092104860908bb082ab2ef45d284c10f262f5a090cbbd07e6048206dc2371509017e02f80db0619028e4e180a3140d04865de8b9516921f545e841038b6a1cd202ac00f0132025403a80b5015e108406b8ac101e2015443440e39556038c4cb40f597122d6c5c38b4905ee2d8a071c34906ed02ae1b8805c8037006c290404d801e140c02d804d0dde026c04a83070af215fc0f981f9235202ac009824908f63dd4352845909d649b429a832b044d02ae007804d00b60bcc18381f323520e6404a832f047e1084560808d81ea10c2041c8f706f61274246405d8592000c22a8da10a9e067c0c4872f18c2317c3a7824d04ed013602d81f900b6023404180b107e207f40888117060e003c04d801305e609241008239040a01348e5812f047e04dc18f83c5015602b40d8856d0af215fc2e985d100ba30fa055c37f0bee185c23c8a2506860d0412f8a18809b016c046808307e20bcc007809b0099020e0fe800f0132025404d801305e6086c626857f057e15e40fc824921da020c0558219043e0ca206dc49f09dd035e3698222815b287c08f89810f761d1c3c880ad0e062f045ed8cd3169d02b64da8259139d02ae1318d28811b016c00781fd048a026404a809b065e0bcc1af823f016e086c626857f0af2005419685b70b6212b46944029826a00a4277825c810712b450f8417238501fe27984ef08f204d461f856c80f70234113400d801a38447aa81df1de1019e8c6846923460e6a02dc65d061101561368430809b098c67a4043939a0d245db402b901213ba007c0070056003c02d806708122b5417f80551669003e007802b0086001c02d80d700ce0fc403f86ef0b0601ec02686e3030e48f417f87bb155e2b343a38791014616d443f8cd315a22b4c31c8509095e44540d8814d04ad013628181870dd648f402687bb0c7214242578747036205fc0a682e680ff016c03383f10086003c03e8bf101aa035c20d802b000e015403d807f0dc601f45f880fb06d2140c0c3923d05fe1eec5578acd0f2221fc669923915a22b4c1de863908f212bc3f591550d7e0f9c279407f8a062cf458a8ac3030e1bac91e84c911b601343df839d031e11e43d1840d16423044223407b96120bfc56540678086003c03e8bf101f60da420d80b7014a029c01f80da80b700ac003832100ab160c007c02b001e001c02d800f000e00ac375805480b728e42438b3880ab016c59c80fb06d2001c021800f030e210c37982d9145e0154518847f146a21fc51391c9015207341e6827f00f5015602a910723f5016e0078007005628ac17a8a288057010c003807f005601f420d80ab07e210242e885d300b611ec0418067166a2c145888ae904a61fd43d6876f24222c9407e847924ca117458e838f0776000c1ce82a315aa49b42ff875a810701f41b48bf100de18e4244845b0bcd019e003804300fe00ac05583f100fa019c20d805b08f6174c91e8cf50f7e0cbc3d587a30fe23dd435281210bee12b458a8aed24222ca407e847924ca2c8406a879a80cf2c2437f8ade80b702ac2e985d1081200ac03e807f0086001c02d8067166a2cdc0418ae906d202745f8845d03322b542fe875a810700ac03e80ab0812001c0338b11166e010c03f8b3500b6106c12987f50fee1eb43d2877b2422098459289ad08f2104c58e80d50bf6133c3cd4067808600ac03e800700fe02ac20485d30ba20fc420d857f0af233d403380830d55016e003805b0157010c015807d083602dc05280a724460f7c12780dc805701fc0078007147a1b9405586ef01c60fc420485d1146228bc51c8187015a48f46cf832f0f7e187c35a87f102fe00ac51685f70d0a130c51b40e381561bbc0038043001e01fc5188a2f01c628e42418a3307320fcc1c7902c81c728bc51e818707f23f1c6cf8c290c4e465c24d8a2a8157003c00380ab147210240078007147e01fc51e80ab1472120c51985fb08fa1bdc0218dab187e3f0c6ac903f029a30a411840ab800e003c51f807f147a02ac51440db87ce169202dc40907e2016a03fc043001e001c2c1857d0aee210c06d85d100fe0e3423f8dab187e356415540db800e003c2c18a2f090e28e40218a3101120fe423f8dab206d035e0e291a8813b371c2b48509075502267f98059242902161db90288107187c06f8556809b2c245618b35162a21fc5944043808607cc026406186de0a5a02dc16b160900ee030803a809b001c007805b081228e41f8804303620b240c982f3030e035c02691c90b7602a410b808d010628f461183d7075d020e23880e2809b040c026405b808607cc021805503620b242b590ef181a47ec0448017060a47242dd80851846080c52f405583620b2402b821b00b5010e04e91a905e6003c003804307e21024081804d0606) (ReplayFast.packedGroup 6 0x41400a85770afa009400a80070afa003c377800b03a2193c04d8099073206b400e803d0a72004c89781010332061c2e8848500de0f4c335827b001900f600e800f002a15f404c81ad012a026c32786550dde002c238869f090a11ac01e84eb21a22b0403883a4803b003c00a80070afa026404a8655016a02bc210805f0202067a003c0150016003c00385c30136025404c801d00a207441cc8385184601541c4846b00b21744058805b0b16159c26d817f018249540d680aa80b702c400783990132025404d86ef000e170c2aa8551010e0b4c92a8ceb00ba054429080c10969016600785010426022422780e90919015600e8385001e0054028839903a2026404a809b0dde002c05a80af00b210842808c4d0da616e46328caf07120b4c7ba88f700d60cbc256808309d611e401580db00660ffc2ac4051801e026c377836b239209548e591a9048a30342b59121232e00642a884c30271007600a85770afa0074012c36b078616ec0ca8050803b003c00a80990aee15f40d680950136002c0e886550c9e0b4c00e808708fe0eac06d8025071211ac01e856d0fe6113c203403d801e10841cc857d0aee1bbc00385c301660d7412280aa803b005432a83990afa02d42108c4d11ee3dd4256832f1a52015200ac015020a00748d481bf001e472412282432396005404d800b00fe0fc4131803d00b501fe00e91a90ad644840df8016807b3c147df81e91c31007600e80150209007600a800f0136002c00e803d0732308c897887b04c612048aa813702d900f60078099223e00f200ec1d1002a003c04c80950136002c00385c3065e0914123803d01ae0fc41cc80b5016207d41c28c23225e0e24235805d0a42030403f83c509b63d24032858b187e150c23c801d071e386c0c48f5a81af003c123803d048a0cbc0e880150136002c626839901ae084c611912f017a166c0d140d78a7203c489780bc807b07440058087016a00f4015c22102f60f647b08f0f03b63f2a00dc0cd00d50056007809b0de615dc2be801506d616ec8d481950baa3034890801b08dd0056007857d0aee1bcc04d800b01ae00542e8802b0c9e06ac00980df04c611fc24280b301b613cc8e18d768357193c01580150ba2035c379800f073215f42bb800b000e170c122824708fe017406d80b3004b009407840b380de02c40078099012a026c0d9402b802a02c42e880d700561bcc0e8800f073215f42bb8099012a026c00581ab0c9e0aac05980130367037c247838908d6030409c40b38a1602cc1238b7f090a13cc1f441ab859207940f08c60802b035c379800f0afa002c2ea8655002a004c05b92230426031444f401581ae086c00786f30baa313404d857d0b6e15dc04c8245016e00541af4199816608843d98b7e81af1bcc05a85d5005615f432a805f020215f437980b50baa003c04a8099015e19540cf405f815e003c04c809505fa01d418780d68057003c04c857d035a066437981d1001e0e642be85770136002c043802b0026092487681ab0ba2193c06f805f04c622720d5c00f0de6004c04a85d504360e94236834f051a084a015c57d0aee003c04d832f00560fc42e8864f035633d443441ab8de6037c1af41a7851e1564542402b801e091419781990de607441cc80950136002c62685d504362b0401584a9017a068e2ca8d29149d066600780950de602d42ea80af0afa026432a81990026067e03a80d68333195400780950de602d42ea8ac1015e07441cc857d0132002c122807501ae03c405ec0bd086209347af8f6107b23d6a0cac00f042a47220c3c2c903ba078465b417b87de3f020b6d05120860f548184155825e148209bca1f0465040e00983ea8203212c17a884e80b7041467a8186804b215c427885b0616218a005c00b0dde009420492490a7634cc1ca85990cba040c184404d8c4a0cf2012c00f00161bbc04d802506ce0d54169866d0d4a044422c84eb026e14840804025801e002c02d81fd01361bbc026865d03f215e41cc81010ba22b9c08b811100120b1c0bd8025014605540b5851f03f609020b5cb95023e278c4eb4025801e026c23d866b004a04e20aac6ef00de440c128836c8203003c1cc805b0cba002c04a81550841002e00780990016102449c86f70202016c2bf81190af2086c05b8d33189a16dc00a8195069e14fc14683ea8203002c204800f012a04041cc865d1a66055656081038ece10c2080c00b020234cc2dc865d0f1104060058939001e025432e8c23044e0924007800b02321974611912f1272102404480b7013e11f4241839901360bcc1978d330b5e03d40808a0902060486090814383061abc2d4862514dd04865398aa11a222a4a081c18304da040c35785970b51040e5c18b5d07422df2080c10114fe2a2c5368af915110406218826d03062dc43578b5281eb03d45048101132226346888994820309b44de89b71a22270207ac98f140226ec0d989e08017046400783990cba016c0fc857f0af207cc00580130492045c088800901ea08641c38671014615b41e2812f051a0402051cae10ba2028a07ac00f00b607e400582490232013404d857903e646a4876865d02d60e6408b80090222004c04a834d24aa11b407a85350b3e1e5c14880a30ada01b428f83c507e2166c0aa40a3987e11cc1c18ae08017046402d85790b86)) (q (ReplayFast.packedGroup 6 0x102060ceaf0efe39ba05fcf39086a3cfa033c86d00cd02f625b84d1143502d61488c93058d01ce7d49015211e02fc84b405580aa0a4a038c07100e63d1415e8e6e8167296419a898a815b117c93640ab871a1a82005c00b023e0bec5c640a381460c046f040a387660ee46f1409f9d4a3c6482b80e520e101de04f8d02806b04fc01a404380ee010a04fc347067e29aa047d169089a023a04ec09d056a0a7c6ed409d9c2e0a6c6f5409183ce07b46f2400f801e40cc5b7902c811b006c149407f80fe402a044ca2b14520524516408782ae004c26f40839dde38340f58fc680ff41341548f0c80f708bc782407786860d04501407385761fa2038c1c31e3101ae58c8b0e80cf0a145074065a1360aa480a406386fe0f2a029c135095500560038053002a1c8a02fc15300d501761fa8b128037032400d401f80ce0e6c21f801e80af0b545d8402b8056351202ac0cd0192082c148405185720a9c7dd404d992607ea020c26f148900ce0198275133100f64fb8a9880730f0c19b4033933209b44e2402ba4a6015c0e780a904cd00a6400833f04790096049824a803b00140dd4019800a27b200bc14717d50056002814c80230ae415d8ea2801f003c1ec8afa801f41141e7904a801b01dc9254007800e10240068421249213642cc83951272003c2c1808c801f001c204800f001a005405b80a71fe60264052809f0f4e10842b285af249213642cc8501189a0e5427184e5095a24e46578a67223e0b4c7ba846d065e121c23e84950846004408b82ef01ea04140158121002d00465338025085e0074008802900320b4413e824d008100a65298989009a2932008ca6314b2290452e80110f250096218801d1502263c544804d14b5006613883f31519005e05e8a46802b01f400780070812003421086d318ca026492484e509c602bc0c58939017615942808c4d072a13646578f75065e0464405848708fa12540828423005608344c98143153500360038487000e24e42048d330b6e003405b83990ed202340038409001a086c62680151a6624e41a7832d001e026c2b2858b0aaa0d7c1244015800e49240078d33001a026c20480b70b6e1da4626821b014e065c1e280d109560ce2008ccf114b5003603e8007001e34cc057809b0da649241c2810f0906109c2784007800e00448c2800f002a1bbc00c800706d203ec00b8521023a02d41f8809901360044006839900aa15442aa86a10d4e0b4c26186c3095a13ac22d803305e211e46e382f3004a0dfc573811f0dc626043df87f10c8e1ad43128bcf177605945d0402599ea04c428f811f13ae2f440c189da802b0064009800706d203ec00b8521016a02c400780950132026c008800d0ba20e6402a85230aa215541248015022e009402f80a30c720b8c014402580aa155412484951846004c191867900ba3f1409a401581f601542a885550402308c897839906d2148408e80b501620fc408d809d2406464c86b80d502b6113c0a7845b0d8606c40e684a300a202b403984c100290066003800d0022005c07d80550aa2003c01283550dde09148e4832f07e2026404d803305e6006408382f10912187c7c2837b095a33d40b986e50c8e16a43fa816303061eb44fe8a150a36281a00cc00706d203ec290800f013600348fd82e30032017c3358138806702d405880fb06d2046c901814f08b63e12012c007001a004400b80fb00aa15441c28399001e09148e483690a4202d405880950132026c0198107004a00e4014c48900ca00a2019c0170ba6174400782452392001c1b480fb0a42026404d8011001a371c067848900660b8c0c7835e806703ec02a855107320cbc1b48521023a02d41f8811b24060354227845b0c3e0d7c905803d006608fc50280150eb613042ca826d0a8100f601e8063132e2aa419e8a64807b00f4031899b141a262a00bc00701f60044006850124060bc42b58119002d017e2e885d306190176611805500f61554124405b85da0bac1c54033834e04941f2803318320efc613405985b6064c174405583aa162a008c00706d2003c0cb801100aa026404a80b1016a0e2c182811b090a053a019cc2d0dbe00ca02ac00f032e001c00886f30baa15f41d2828b04250146277806301c600f44cd82ff131500f650f880e806703cc60c8b6d13fa48e444c83da802300440068007001e17442e980330aaa465c0588496806703ec1b480330a420c5c18f8248806703ec1b483a8803f10cc21e909e8023003400781970426004488f800f001a065c109801f000e0a1c066801104b603ec20880af0732308c897843101a2313425592550a0200647f9848d013647ec17782f305160924197835f08420e9414084ad003a00cc6948a4f151e2a8c53c83f30f25007601e801d0276078c094403d9c9a2de40f18040806338840f48f0c803b1ecc1e881e903b637ca006c07d000e0c0c07d811b001e026c00684851881003604a830300fa03ec08d8517001a072c1e283df0912031487d400d860601f407d811b0a2e1424012400b85ea0b0a003c00d000e002c00785790136025404c807d083608441c480c304b60074058852100621b3c227802508f211dc86880191fe500962448c3f01210076007800b000e01f420d82110af200341098ae1018e03a4280848c802b40c481d83b51c4900362c18007800e) (ReplayFast.packedGroup 6 0x156058803e80a3033c5e4403f800e01f405b8dc5003a01f404c8007002e025401f81ef004a44f4297926d03ae0da436083670d920b2400181b1192e08742c286a10ad2098c6a88d6f18d60ed4005403f803a01f404c8095000e005c1c48025016e44f41f881d9022e0c1c18181f903e60024297926d00aa010c01f847d0a1e0f8c61f801f0ada01440b083c50e46047c5c789d101ae23dc13189e280a3007c0b08bad17862e3c5a387d5177100fe03e8050803b007403e910f003a045408780790732056a01dcaff163e0fec586401d803a00fc05b823b0f4e197401d403f803a121c09d403ba44600fc2d2401d800e1634012801d007602dc06e9222807706bc003801d03fe15ac2c285510a8606c4164818d0a5e02c4012913d03b2075c08d80e32306277c07b80fd08ea0154287916d225e007c2528090803b009489e8117060607e400e80b7014e3fcc05b821b22660094003852f031a49b4045803b01421da4149819b05ba01ec28c403b81420a4c16e8018803b0444012913d022e07e4004820f0606076400380b10a4214bc9368055027611f4289850f187e0f8c00f80430076058400e8acf028e0062048c1610039023e353801f012102365f689f913c63082041c1591e4e38f40c48f6c808709cc8a2403b86ca0d6c18e869e805330f456c8bf4804b001c01d8029013600940d48029012e03b40498025032207e423540258052024c04b80ed01b61214003858d02220e6401480ed00121214241809b08f2001c181802500260c6c01b818d173e301c1e380190086086c0af80c509ce11641c98071029a2fa2021c0070a5e024c04b80b10a42048c093810109b6310c233402580520c0c08882f3073203b400484850906026c23c8007065e054c012852109ba03140c68c070042010c00380c5141233d409e4043960a051448a4029800e00ec003814f005203ec1b4820f000e0c0c932851707be072c64b81668053001c014803b80fa053a014c0290132025405a8013000e120c01d846b01d2043201dc58f0076001c1cc8029022e0bcc242848308f202d4114842d03b2050c11d9133043613740628057011a010c04191f922de19b40478243222612ac06080c9026e0af40a080e513f9020e0418056811b415c718907520be151c6e5408393b22b9c2a982d480af495c02b403b8b1e001c1cc8029022e120c23c80b5002610b40ec8143042608ec10d80b909ba2c6c036827d03f2028c2a4803b1ba23abc1da8eb680770ae48ae40298052061405a8013005203bc07483eb016e00a424280b5000e0fc4030845f08b6042c08b84850906004c0ff818d0a5e06c408282c90d4e083c1ef81c7180e00640418321007500a60d7802880c3001c2c64029890600a49118051800e3522014c399001212142418479016a001c1798029031a14bc0289133180e0314030800501e501461f880b100c202340028057067e0142014c2f30012001c2978029237a03d4066821b09ba01b2066c3f101620234031813e8053001c0c68009027644cc10d8c0709ba45a4014806c816b033408a8485000e1634066848301c202d4074800708360436205821281c3001c0a780cd01d203bc05a841b07d60d6c1b380e0819b033405a80950132036c03e8007029d036e003801708d502160428e1a819b0d6c1b380cd015e1584066807d06b6001c09985330a5612142c340cd816a052408d40838642020a05ac1170232163c1838399021a091c0048245013208a417980070906050c89980b7018a2e7c5f5818d07d61da405a835f0902455490980cd237a3fdc7bf8fb3049a036a05ac0c5065e0d5409281130e7e444c05a869b08cd044e062813e821b045c08680a90732001c242817d02e20d94050818d180e0b7488982930bda324c1e9812508cd04361cc81550226043403c81f702b700242d24155828602da0a8c4570539053e242858c829b2b345688ac70faa2aba0a4c48302761e9a09ac03309962a9a06fc0df0269051e9059167044a19cc2514143890604ea09fccf502d504f6002838118722e1460087d5188904ee003840a827305bc52d405d8b920174599402d815e083c0164137a0e63afc15c8f40826704cc193413593ae12fc5eb40e581be04d412f80e4826b132c2588a128263072468b40519d020144774409195c62c845918acf05ee2bca041ccf515a9016e67a8b1c801b003415a829f074e3bfa029c05b0d86014a018c083012200c2066c0cd143e288c25e8a1a82430c9409e8450817702ec09040a381463a42008cc0b0021031658d80c4819b132c06640ad8caa02b2047d0ed011d04a60cb854c805b0d9c01641258d3207c2090cc8504d1041e01f814e820b004430e90d681eb00ec07a82648203057c093812d085503d61a2803a81e706dc7e8401d93a22b3c5e48bc50dd20072071c30317e101ee031801106060a4a008c01101c601ec15b8e6880f70ac41578e74802301ec0088f11057a399a078c3351229039626584b11439038e15982ad056a3aa2066c4d50199037e25884cb13a9036e85d8f411f66431c3cf8ebe80cb019479340d786ce0552068c6f10a29033e1378b46819b12fc62540c988b2045c03840c78a520a42062c35308062af2061c26f137d01360268618817b2e7419a89cc80cf21b405e8066808300cc19a804114f609b45b2404184ea))) (q (q (ReplayFast.packedGroup 5 0x2a345258a95041229fa017c023071e00f454b899301e229da013c0071b8a002a011ca87131e06d41a08a5a801f1974005c06100030074012800700fa00fc0b8817702fa029405380a9000211fc243830709ba106c08d800b008a01240d28129048e090c0908655018a102c807800f1762495c5d989cd017a0c42007c06d0cb215ec0558262801b33d460f400b80fa0004183803f02ee046c054817d02e200946208108800300fc05480a702fa05dc0b8801d00fa009400380230236009c23e84dd000201140d2844f0162002c37a804c8017029c052807d02ee046c02281290836091c1218121034a00940238229000e00340c6876900b2002c007400d8152001c504806d031a27643b480c308020e3c8078072800300fc0bb817d02e2001c012801d00fa029405380a90046046c20d802708fa137402381d903fe0424297818d24da15ac16291710ed216142a180550132084c09480b9005e10c492b807d007e05dc011811b004a0074003817102fa029405380a90836009c0238055031a1da40ff856b03b214bc9368109058a026409482130172035423e84dd22e216142a1805324061b0c35d851509e21a841978355005e003c2568229013a0004383872d001a0fdc0a5871b0f46013c028844906e60f3c05f4051856a0a7c3d98f00809f0bfc610400d80ca00341b98f44805f00741148025000e2824051806f00a206743958733071e1d4438581c100d200bc0279013040e4232037c0a300de01e415a809d05360ee480b40798eb6021415483b3201101be3a5807e804f106c2448027008a06942278ff3031a0b3a013c109058243ea011c1f9007e05f4013847d000e015401283030152008c297818d0256108c3b480290a220a0c0378d81053100a628a86b90b25008e0138007003a01f402a80250606045c01f817702e2005c297818d24da084c3b480d3018e0a44011851109e20d540dc4023822e00fc0bb8171003a015403e8007002e084c0698279004a14bc93681f302fa009c23e84dd227a0c0c17980a901a2145400f86d700460234504806d00a2091402b83f707b61dd43af84010051015e021808316ae0f7413e402783f2007403e803f000e0094244809900ae13ac013841d002e0faa013c02500ae13ac01f80a71fe612240b88007091a009c31a80ff0ed1015e03e801d007e02a40538ff300aa001c0628025091244f4181811705e608a403c9113002e14bc0f9926d0426450c39f841d00ae037c0518e5303123dfa03cc07d003a00fc05480a71fe6015400380c5004a122418180a502fa05c41148391091a009c35d86c30c6a019c2b185851ca63d047bf85430311) (ReplayFast.packedGroup 4 0x1c32e818d004a046400b8111227a017c06c8769086200040ae8117004a44f4003865d0006003423e852f0232005c06c818d0222017c3b480290846007c2c681f902a600dc0c08ff30136301c5cf8005001e2bfc01d8056801b001c32e858d03f20464088800102a6005c01b81811fe603640ae832f013606346038025227a000c0218b9f022e0bcc062800d0042020c384801d088210ec75f401d80ba016a00dc0e700350036062800d052e00144ff401b810e041c3b28102801f001428c400b82c2238a001c52f24d9000601280070002003c013800b02f20114001858d090e0314164836706d6357c69281e1005d002e013800f0002007401280070016121c01180a901320f0c1cb80b70426043c08a8561025e020400d88a50196031401584eb00ce090c01f8ff72092079c7a040238016121c00380c500620454013800f004602ec01e4023806202bc2b0811d001600940b4810f00ea121c0138001000e008c0198fdb005e0e3c42f802c806701d40038039026a00cc553802d00822b9201ecc65044100c6005848708fe009c0078001003a009400380b70436025404c80a72446137409480c5230a00f41508030807b031489e803d004604e41c7902d0caa0a843a5403f848609140a8803f013d011601282ca807f0544059403d952e)) (q (ReplayFast.packedGroup 3 0x11540058011034231ac01a85568017045c00240098002055c002c0030002026c0028025227a06a40044005800605e4012926503f244f400440038002009404b801b000600040498097000a004c11540058002054c1b0800102ba054c0018025227a024c04b80072446046c235875301f206440cb853d06762fac1d683e303b2195400f80430015000e0038025000244f404d81190cba045c0888b9f002e16340c6800301c600dc0fc8043180e001400c800d016e029c3b48ff30336003c03880630076444c593806b1cee09c4341400d8002001c04d8025000614bc89e80b10a4205d40918127025a10a404740058002) (q (ReplayFast.packedGroup 2 0xb240d8802500160c5404d855b0eca005409880888013001408a800700020014075911f01ce000c16481b10d921b04012809b24d61d9400a86a306e201dc68b4007800a001c00480ad0caa14ba004c009002601f40ec8001000a039c00186c906ce1b041b480250136156c93583a3030a1a8c025913d0086) (ReplayFast.packedGroup 0 0x1408a8005000e00248df800306ce0da40008bb501ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29458 : (runProg 6 (evenMask 217) (s29458,get4 s29458 0) p29458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R (R Z7562 u88 88) u118 118),(R u1 Z3 1)⟩,⟨Z1023,(R Z5155 u100 100),Z1023,Z1023⟩,⟨(R u38 Z2042 38),Z5647,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2984,Z6786,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z211 1),(R Z4260 u90 90),(R Z7732 u118 118),(R u1 Z211 1)⟩,⟨Z1256,(R Z5271 u100 100),Z1256,Z1256⟩,⟨(R u108 Z2280 108),Z6102,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3192,(R Z7084 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z551 79),(R Z4440 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1412 32),(R Z5376 u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6298,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z7225 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4724,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5491,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2688 116),Z6534,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3641,(R Z7381 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4136 u90 90),Z7635,(R u65 Z29 65)⟩,⟨Z1071,Z5188,Z1071,Z1071⟩,⟨Z2128,(R Z5772 u100 100),Z2128,Z2128⟩,⟨(R u63 Z3019 63),Z6822,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4310,(R Z7764 u118 118),(R u15 Z314 15)⟩,⟨Z1293,Z5301,Z1293,Z1293⟩,⟨Z2340,Z6136,Z2340,Z2340⟩,⟨(R Z3225 u118 118),Z7112,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z5401,Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6368 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7247,Z3458,Z3458⟩⟩,⟨⟨Z888,Z5075,Z888,Z888⟩,⟨Z1771,(R Z5526 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2745 113),(R Z6594 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3708,Z7437,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4188,Z7660,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1107,(R Z5208 u90 90),Z1107,Z1107⟩,⟨Z2156,Z5843,Z2156,Z2156⟩,⟨(R Z3093 u52 52),Z6844,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,Z7807,(R u65 Z434 65)⟩,⟨Z1311,Z5324,Z1311,Z1311⟩,⟨Z2358,Z6190,Z2358,Z2358⟩,⟨(R u127 Z3252 127),Z7157,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R Z4584 u100 100),Z690,Z690⟩,⟨(R u32 Z1512 32),(R Z5419 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2540 113),Z6422,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩,⟨⟨Z940,Z5096,Z940,Z940⟩,⟨(R u38 Z1874 38),(R (R Z5565 u90 90) u103 103),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2855 u103 103),Z6672,(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3761,(R Z7502 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4228,Z7699,(R u65 Z129 65)⟩,⟨Z1174,(R Z5229 u90 90),Z1174,Z1174⟩,⟨Z2179,(R Z5974 u88 88),Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7038,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4392 u90 90) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1375,(R Z5344 u103 103),Z1375,Z1375⟩,⟨Z2384,Z6234,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z7195,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4668,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1550 u96 96),Z5447,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2609 49),Z6468,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3578,(R Z7341 u118 118),Z3578,Z3578⟩⟩,⟨⟨Z975,(R Z5117 u100 100),Z975,Z975⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z5584 u90 90),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u49 Z2932 49),Z6754,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3831,(R (R Z7529 u88 88) u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3880,Z7569,(R u1 Z8 1)⟩,⟨Z1037,(R Z5169 u103 103),Z1037,Z1037⟩,⟨(R u72 Z2076 72),(R Z5683 u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2990,(R Z6797 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4274 u100 100),Z7737,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,(R Z5275 u100 100),Z1274,Z1274⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6110,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3197,(R (R Z7093 u88 88) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z594 76),Z4454,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5380 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6318,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3353,Z7229,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5058,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5505,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6544,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3653,(R Z7399 u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u100 100),Z7643,(R u65 Z34 65)⟩,⟨Z1076,(R Z5194 u90 90),Z1076,Z1076⟩,⟨Z2134,(R Z5783 u100 100),Z2134,Z2134⟩,⟨(R u63 Z3037 63),Z6828,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4318,Z7772,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1297,Z5308,Z1297,Z1297⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨(R Z3229 u118 118),Z7127,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4502,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z5406,Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z6378 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7251,Z3467,Z3467⟩⟩,⟨⟨(R Z912 u90 90),Z5082,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1789,(R Z5530 u90 90),Z1789,Z1789⟩,⟨(R u38 Z2770 38),Z6616,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3718,Z7446,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,Z7669,(R u65 Z71 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5214 u103 103),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2162 u44 44),Z5864,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3097 u44 44) u52 52),Z6849,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R Z7832 u118 118),(R u65 Z446 65)⟩,⟨Z1344,(R Z5328 u90 90),Z1344,Z1344⟩,⟨(R u38 Z2362 38),Z6200,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3256 127),(R Z7172 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4632 u103 103),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1516 32),(R Z5427 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2548 49),Z6434,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3539,(R Z7288 u118 118),Z3539,Z3539⟩⟩,⟨⟨Z950,(R Z5102 u90 90),Z950,Z950⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5569 u90 90),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2880 u52 52),Z6731,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3765,(R Z7506 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4238,Z7705,(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1180 u88 88),(R Z5233 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R u127 Z3152 127),Z7042,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4404 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨(R Z2395 u102 102),Z6246,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7204 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5467 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6490,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3595,Z7352,Z3595,Z3595⟩⟩,⟨⟨Z982,Z5125,Z982,Z982⟩,⟨Z1998,Z5594,Z1998,Z1998⟩,⟨(R u113 Z2947 113),(R Z6762 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3848,(R (R Z7537 u88 88) u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7587,(R u65 Z21 65)⟩,⟨Z1048,Z5177,Z1048,Z1048⟩,⟨Z2108,Z5696,Z2108,Z2108⟩,⟨Z3008,(R Z6802 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z239 65),Z4290,Z7742,(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R Z5289 u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2317,Z6120,Z2317,Z2317⟩,⟨Z3201,Z7098,Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4466,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1470 u31 31),(R Z5393 u103 103),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u108 Z2492 108),Z6346,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3417,Z7237,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5065 u103 103),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1729 38),(R Z5515 u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2700,Z6556,Z2700,Z2700⟩,⟨Z3680,(R Z7404 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4164,Z7648,(R u1 Z39 1)⟩,⟨Z1081,(R Z5200 u103 103),Z1081,Z1081⟩,⟨Z2142,(R Z5787 u100 100),Z2142,Z2142⟩,⟨(R u127 Z3056 127),Z6832,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4330 u100 100),Z7781,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1301,Z5314,Z1301,Z1301⟩,⟨(R u38 Z2350 38),Z6168,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),Z7131,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4562 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1501 32),Z5410,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2532 113),(R Z6400 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7258,Z3493,Z3493⟩⟩,⟨⟨Z917,Z5086,Z917,Z917⟩,⟨(R Z1817 u103 103),(R (R Z5547 u90 90) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2814 63),Z6630,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7459 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4204,(R Z7683 u118 118),(R u1 Z104 1)⟩,⟨Z1141,Z5219,Z1141,Z1141⟩,⟨Z2168,Z5915,Z2168,Z2168⟩,⟨(R u116 Z3106 116),(R Z6861 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1362 u31 31),(R Z5334 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u38 Z2366 38),Z6208,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),Z7181,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R Z4644 u103 103),Z703,Z703⟩,⟨Z1525,Z5431,Z1525,Z1525⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6450,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3553,(R Z7309 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z965,(R Z5108 u90 90),Z965,Z965⟩,⟨(R u38 Z1927 38),(R Z5573 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2891 116),Z6741,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3813,(R Z7515 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4248,Z7712,(R (R Z166 u8 8) u12 12)⟩,⟨(R u32 Z1193 32),Z5243,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2219 108),Z5992,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),Z7047,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4414 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1393,(R Z5353 u100 100),Z1393,Z1393⟩,⟨(R Z2399 u102 102),Z6262,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7211 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4694,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1624 32),(R Z5471 u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2634 113),Z6500,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7358,Z3614,Z3614⟩⟩,⟨⟨(R u116 Z1000 116),Z5134,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2030,(R Z5615 u100 100),Z2030,Z2030⟩,⟨(R u113 Z2956 113),Z6769,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,(R (R Z7544 u88 88) u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,Z7604,(R u65 Z25 65)⟩,⟨Z1058,Z5182,Z1058,Z1058⟩,⟨Z2119,(R (R Z5764 u100 100) u103 103),Z2119,Z2119⟩,⟨(R Z3015 u90 90),Z6818,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z4300,(R Z7752 u118 118),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1289,Z5295,Z1289,Z1289⟩,⟨Z2326,Z6128,Z2326,Z2326⟩,⟨Z3216,Z7106,Z3216,Z3216⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4482 u103 103),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1481,Z5397,Z1481,Z1481⟩,⟨(R u49 Z2510 49),(R Z6359 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,Z7241,Z3452,Z3452⟩⟩,⟨⟨Z864,Z5070,Z864,Z864⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5519 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z6568,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7426,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4174,Z7654,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1089,Z5204,Z1089,Z1089⟩,⟨Z2146,(R Z5832 u103 103),Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z6839,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4342,Z7797,Z406⟩,⟨Z1305,Z5320,Z1305,Z1305⟩,⟨Z2354,Z6182,Z2354,Z2354⟩,⟨(R u127 Z3248 127),Z7144,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4574 u100 100),Z669,Z669⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6408,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨Z934,Z5090,Z934,Z934⟩,⟨Z1831,(R (R Z5559 u90 90) u103 103),Z1831,Z1831⟩,⟨(R u127 Z2837 127),Z6658,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R Z7488 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4216 u100 100),Z7693,(R u65 Z118 65)⟩,⟨(R Z1155 u31 31),(R Z5223 u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2174 108),Z5962,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6870,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z477,(R Z4376 u90 90),Z477,Z477⟩,⟨(R Z1367 u31 31),(R Z5338 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2377,(R Z6226 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3265 63),Z7190,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4656,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1546,Z5437,Z1546,Z1546⟩,⟨(R u113 Z2576 113),Z6458,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3564,Z7321,Z3564,Z3564⟩⟩,⟨⟨Z970,(R Z5112 u90 90),Z970,Z970⟩,⟨(R u38 Z1936 38),(R Z5579 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2920 49),(R Z6750 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3826,(R Z7523 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4256,(R Z7721 u118 118),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1235,Z5254,Z1235,Z1235⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6014,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3175,Z7060,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4420 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1399 32),Z5361,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u96 96),Z7216,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5484 u103 103),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u116 Z2680 116),(R Z6526 u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3618,(R Z7368 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u116 Z1011 116),(R Z5150 u100 100),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2035,Z5639,Z2035,Z2035⟩,⟨Z2968,(R Z6777 u118 118),Z2968,Z2968⟩,⟨Z3866,(R (R Z7550 u88 88) u118 118),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z7563 u88 88),(R u1 Z4 1)⟩,⟨Z1025,(R Z5156 u100 100),Z1025,Z1025⟩,⟨(R u38 Z2044 38),Z5648,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2986,(R Z6791 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z213 1),Z4262,Z7733,(R u1 Z213 1)⟩,⟨Z1259,(R Z5272 u100 100),Z1259,Z1259⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6104,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3194,(R Z7085 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4444,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),(R Z5377 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2454,Z6302,Z2454,Z2454⟩,⟨Z3328,Z7226,Z3328,Z3328⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4728,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5497,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2691 116),Z6538,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3642,Z7382,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,Z7636,(R u65 Z30 65)⟩,⟨Z1072,Z5189,Z1072,Z1072⟩,⟨Z2130,(R Z5773 u100 100),Z2130,Z2130⟩,⟨(R u63 Z3023 63),Z6823,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4314 u90 90),Z7765,(R u15 Z320 15)⟩,⟨Z1294,Z5303,Z1294,Z1294⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨Z3226,Z7117,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,Z5402,Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z6372 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7248,Z3460,Z3460⟩⟩,⟨⟨Z889,Z5076,Z889,Z889⟩,⟨Z1772,(R Z5527 u90 90),Z1772,Z1772⟩,⟨(R Z2750 u118 118),Z6600,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3710,(R Z7442 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4190,Z7663,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1108 70),Z5209,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R Z2157 u44 44),Z5853,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6846 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R Z7813 u118 118),(R u65 Z437 65)⟩,⟨Z1314,Z5325,Z1314,Z1314⟩,⟨(R u38 Z2359 38),Z6192,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3253 127),Z7159,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4588 u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1513 32),(R (R Z5421 u90 90) u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2541,Z6424,Z2541,Z2541⟩,⟨Z3521,(R Z7276 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z941,Z5098,Z941,Z941⟩,⟨(R u38 Z1875 38),(R Z5566 u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2859,(R Z6696 u118 118),Z2859,Z2859⟩,⟨Z3762,(R Z7503 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4230,Z7701,(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R Z5230 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,(R Z5976 u88 88),Z2181,Z2181⟩,⟨(R u63 Z3128 63),(R Z7039 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z484,(R Z4394 u90 90),Z484,Z484⟩,⟨Z1376,Z5345,Z1376,Z1376⟩,⟨Z2386,(R Z6238 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R Z7200 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4672,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1551 u90 90),Z5450,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2610 49),Z6470,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z7345,Z3589,Z3589⟩⟩,⟨⟨Z976,(R Z5119 u103 103),Z976,Z976⟩,⟨(R u38 (R Z1950 u6 6) 38),(R Z5585 u90 90),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u113 Z2940 113),Z6755,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3832,(R Z7530 u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7571,(R u1 Z9 1)⟩,⟨Z1038,(R Z5170 u103 103),Z1038,Z1038⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5685 u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2997,(R Z6798 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z232 65),(R Z4276 u100 100),(R Z7739 u118 118),(R u65 Z232 65)⟩,⟨Z1277,(R Z5276 u100 100),Z1277,Z1277⟩,⟨Z2295,(R Z6114 u88 88),Z2295,Z2295⟩,⟨Z3198,(R Z7094 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4456,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1447,(R Z5381 u100 100),Z1447,Z1447⟩,⟨Z2478,Z6326,Z2478,Z2478⟩,⟨Z3357,Z7230,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5059 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6546,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3658,(R Z7400 u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,(R Z4158 u103 103),Z7644,Z35⟩,⟨Z1077,Z5195,Z1077,Z1077⟩,⟨Z2135,(R Z5784 u100 100),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6829,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4320,(R Z7774 u118 118),(R u79 Z340 79)⟩,⟨Z1298,Z5309,Z1298,Z1298⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z7128,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z5407,Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z6380 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z7253,Z3488,Z3488⟩⟩,⟨⟨Z913,Z5083,Z913,Z913⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5531 u90 90),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u38 Z2773 38),(R Z6622 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3719,(R Z7451 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,(R Z4198 u90 90),(R Z7671 u118 118),Z88⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨(R u108 Z2163 108),Z5865,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u116 Z3099 116),(R Z6854 u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4360,Z7839,(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5330 u90 90) u100 100),Z1345,Z1345⟩,⟨(R u38 Z2363 38),Z6202,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3257 127),(R Z7174 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4634 u103 103),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1518,(R Z5428 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2549 49),(R Z6442 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,Z7289,Z3542,Z3542⟩⟩,⟨⟨Z951,(R Z5103 u90 90),Z951,Z951⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5570 u90 90),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2883,Z6735,Z2883,Z2883⟩,⟨Z3773,(R (R Z7510 u88 88) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4240,Z7708,(R (R Z163 u8 8) u12 12)⟩,⟨(R u32 Z1184 32),(R Z5234 u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2212 u44 44),Z5986,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z7043,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4406 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1389,Z5349,Z1389,Z1389⟩,⟨(R Z2396 u102 102),Z6250,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7205 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5468 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6492,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3596,Z7354,Z3596,Z3596⟩⟩,⟨⟨Z984,(R Z5128 u100 100),Z984,Z984⟩,⟨Z1999,Z5596,Z1999,Z1999⟩,⟨(R u113 Z2952 113),Z6763,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,(R Z7538 u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,Z7588,(R u65 Z22 65)⟩,⟨Z1051,Z5178,Z1051,Z1051⟩,⟨Z2110,Z5700,Z2110,Z2110⟩,⟨Z3012,(R (R Z6804 u88 88) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),Z4294,Z7744,(R u72 (R u70 Z275 70) 72)⟩,⟨(R Z1285 u90 90),(R Z5290 u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z6122,Z2318,Z2318⟩,⟨Z3203,Z7099,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z605 76),Z4468,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1471 u31 31),(R Z5394 u103 103),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u108 Z2497 108),(R Z6350 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3418,Z7238,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5066,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1736,(R Z5516 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2706 49),(R Z6562 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,(R (R Z7409 u88 88) u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R Z7650 u118 118),(R u1 Z43 1)⟩,⟨Z1083,Z5201,Z1083,Z1083⟩,⟨Z2143,(R Z5788 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z6835,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4332 u100 100),Z7783,(R u72 Z386 72)⟩,⟨Z1302,Z5315,Z1302,Z1302⟩,⟨Z2351,Z6170,Z2351,Z2351⟩,⟨(R u63 Z3238 63),Z7133,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4564 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1502 32),Z5412,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2533 113),Z6402,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z7259,Z3495,Z3495⟩⟩,⟨⟨Z922,Z5087,Z922,Z922⟩,⟨Z1819,(R (R Z5548 u90 90) u100 100),Z1819,Z1819⟩,⟨(R u63 Z2815 63),Z6632,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3738,Z7470,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,Z7688,(R u65 Z115 65)⟩,⟨Z1142,Z5220,Z1142,Z1142⟩,⟨Z2169,Z5951,Z2169,Z2169⟩,⟨(R u116 Z3108 116),Z6865,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z455,(R Z4370 u90 90),Z455,Z455⟩,⟨(R Z1363 u31 31),(R Z5335 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2367,Z6210,Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z7184,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4648 u103 103),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1534,(R Z5433 u100 100),Z1534,Z1534⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6452,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3555,(R Z7313 u88 88),Z3555,Z3555⟩⟩,⟨⟨Z966,(R Z5109 u90 90),Z966,Z966⟩,⟨(R u38 Z1929 38),(R Z5575 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 Z2902 116),Z6742,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3816,(R (R Z7520 u88 88) u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4250,Z7714,(R (R Z167 u8 8) u12 12)⟩,⟨(R u32 Z1197 32),Z5245,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2223 108),Z6000,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),(R Z7051 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R Z4416 u90 90),Z512,Z512⟩,⟨Z1394,Z5356,Z1394,Z1394⟩,⟨(R Z2400 u102 102),Z6268,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3295 127),(R (R Z7213 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5472 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2635 113),Z6502,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7360 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u116 Z1005 116),Z5135,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z2031 38),(R Z5628 u103 103),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2958 113),Z6771,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R Z7545 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,Z7617,(R u65 Z26 65)⟩,⟨Z1063,Z5183,Z1063,Z1063⟩,⟨Z2121,(R (R Z5765 u100 100) u103 103),Z2121,Z2121⟩,⟨(R Z3016 u90 90),Z6819,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z4304,Z7753,(R u72 (R u70 Z287 70) 72)⟩,⟨Z1290,Z5296,Z1290,Z1290⟩,⟨Z2327,Z6130,Z2327,Z2327⟩,⟨Z3219,Z7107,Z3219,Z3219⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4484 u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1482,Z5398,Z1482,Z1482⟩,⟨(R u49 Z2511 49),(R Z6362 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3454,Z7242,Z3454,Z3454⟩⟩,⟨⟨Z885,Z5071,Z885,Z885⟩,⟨(R Z1762 u100 100),(R Z5520 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2739 113),Z6572,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3691,Z7427,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4176,Z7656,(R u65 Z64 65)⟩,⟨Z1091,Z5205,Z1091,Z1091⟩,⟨Z2153,(R Z5833 u103 103),Z2153,Z2153⟩,⟨Z3068,Z6840,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4344,Z7799,(R u1 Z414 1)⟩,⟨Z1306,Z5321,Z1306,Z1306⟩,⟨Z2355,Z6184,Z2355,Z2355⟩,⟨(R u127 Z3249 127),Z7146,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4576 u100 100),Z671,Z671⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7268,Z3506,Z3506⟩⟩,⟨⟨Z935,(R Z5092 u100 100),Z935,Z935⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5560 u90 90) u103 103),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 Z2841 127),(R Z6666 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R Z7490 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4222 u103 103),(R Z7695 u118 118),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5225 u90 90) u100 100),Z1167,Z1167⟩,⟨(R u108 Z2175 108),Z5964,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u116 Z3115 116),Z6873,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z478,(R (R Z4382 u90 90) u100 100),Z478,Z478⟩,⟨Z1369,(R Z5339 u90 90),Z1369,Z1369⟩,⟨Z2378,(R Z6228 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z7191,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,Z4658,Z716,Z716⟩,⟨(R (R Z1547 u90 90) u96 96),Z5439,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2577 113),Z6460,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3566,Z7333,Z3566,Z3566⟩⟩,⟨⟨Z971,(R Z5113 u90 90),Z971,Z971⟩,⟨(R u38 Z1938 38),(R Z5580 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2921 49),Z6751,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3827,(R Z7524 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4257 u90 90),Z7722,(R u72 Z179 72)⟩,⟨Z1236,Z5255,Z1236,Z1236⟩,⟨(R u108 Z2274 108),(R Z6022 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,Z7062,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4424,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u32 Z1401 32),Z5362,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4712,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R Z5485 u103 103),Z1659,Z1659⟩,⟨(R u116 Z2682 116),(R Z6528 u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3619,Z7370,Z3619,Z3619⟩⟩,⟨⟨(R u116 Z1012 116),(R Z5152 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2036,Z5641,Z2036,Z2036⟩,⟨Z2977,(R Z6779 u88 88),Z2977,Z2977⟩,⟨Z3868,(R Z7551 u88 88),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R (R Z7566 u88 88) u118 118),(R u1 Z5 1)⟩,⟨Z1031,(R Z5166 u103 103),Z1031,Z1031⟩,⟨Z2047,(R Z5668 u100 100),Z2047,Z2047⟩,⟨Z2987,(R Z6794 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4264,Z7734,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1260,(R Z5273 u100 100),Z1260,Z1260⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6106,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3195,(R Z7089 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),(R Z5378 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2475 u44 44),Z6306,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),Z4732,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5503,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6540,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3649,Z7387,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4144,(R Z7641 u118 118),(R u65 Z31 65)⟩,⟨Z1074,Z5192,Z1074,Z1074⟩,⟨Z2131,(R Z5777 u100 100),Z2131,Z2131⟩,⟨(R u63 Z3024 63),Z6825,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4315 u90 90),(R Z7768 u118 118),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1295,Z5304,Z1295,Z1295⟩,⟨Z2343,Z6144,Z2343,Z2343⟩,⟨(R Z3227 u118 118),Z7121,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4498,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z5404,Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R Z6374 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z7249,Z3463,Z3463⟩⟩,⟨⟨Z903,(R Z5078 u100 100),Z903,Z903⟩,⟨Z1786,(R Z5528 u90 90),Z1786,Z1786⟩,⟨(R u38 Z2767 38),Z6604,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3713,Z7443,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R Z7665 u118 118),(R u65 Z69 65)⟩,⟨(R u70 Z1110 70),Z5210,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2158 u44 44),Z5857,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6847,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,Z7814,(R u65 Z440 65)⟩,⟨Z1341,Z5326,Z1341,Z1341⟩,⟨Z2360,Z6194,Z2360,Z2360⟩,⟨(R u127 Z3254 127),Z7162,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4624 u103 103),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1514 32),(R (R Z5423 u90 90) u103 103),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2546 49),Z6426,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,Z7277,Z3528,Z3528⟩⟩,⟨⟨Z948,Z5099,Z948,Z948⟩,⟨(R u38 Z1879 38),(R Z5567 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2874,Z6698,Z2874,Z2874⟩,⟨Z3763,(R Z7504 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z139,Z4232,(R Z7703 u118 118),Z139⟩,⟨(R Z1177 u88 88),(R Z5231 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,Z5978,Z2182,Z2182⟩,⟨(R u63 Z3140 63),Z7040,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4396 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1381,Z5346,Z1381,Z1381⟩,⟨Z2390,Z6242,Z2390,Z2390⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7201,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5451,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6472,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3591,Z7346,Z3591,Z3591⟩⟩,⟨⟨Z978,Z5121,Z978,Z978⟩,⟨Z1978,(R Z5586 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6757,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3842,(R Z7532 u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7577,(R u1 Z18 1)⟩,⟨Z1045,Z5173,Z1045,Z1045⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z3002,(R Z6799 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R Z4282 u103 103),Z7740,(R u65 Z237 65)⟩,⟨Z1280,(R Z5285 u103 103),Z1280,Z1280⟩,⟨Z2300,(R Z6116 u88 88),Z2300,Z2300⟩,⟨Z3199,Z7096,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z599 76),Z4460,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1452,(R Z5390 u103 103),Z1452,Z1452⟩,⟨(R Z2479 u44 44),Z6334,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3359,Z7231,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5060,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R (R Z5511 u90 90) u100 100),Z1712,Z1712⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6548,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3672,(R Z7401 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4160 u103 103),Z7645,(R u1 Z37 1)⟩,⟨Z1078,Z5196,Z1078,Z1078⟩,⟨Z2136,(R Z5785 u100 100),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z6830,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4322,Z7776,(R u79 Z343 79)⟩,⟨Z1299,Z5311,Z1299,Z1299⟩,⟨Z2348,(R Z6162 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z7129,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z5408,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7255 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z914 u90 90),Z5084,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5544 u90 90) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2775,(R Z6624 u118 118),Z2775,Z2775⟩,⟨Z3722,Z7453,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4200 u90 90),Z7672,(R u1 Z91 1)⟩,⟨Z1130,Z5216,Z1130,Z1130⟩,⟨(R u108 Z2165 108),Z5869,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3100 108),Z6856,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4362,(R Z7851 u118 118),(R u65 Z449 65)⟩,⟨Z1355,(R (R Z5332 u90 90) u103 103),Z1355,Z1355⟩,⟨Z2364,Z6204,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z7176,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4636 u103 103),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1519,(R Z5429 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2550 49),Z6446,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3546,(R Z7292 u118 118),Z3546,Z3546⟩⟩,⟨⟨Z960,(R (R Z5105 u90 90) u100 100),Z960,Z960⟩,⟨(R Z1922 u102 102),(R Z5571 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2884 u52 52),Z6738,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3774,(R Z7512 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4242,(R Z7710 u118 118),(R Z164 u8 8)⟩,⟨(R u32 Z1187 32),(R Z5237 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2214 u44 44),Z5988,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z7044,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4408 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1390,Z5350,Z1390,Z1390⟩,⟨Z2397,Z6252,Z2397,Z2397⟩,⟨(R u127 Z3291 127),(R Z7206 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4688,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1617 32),(R Z5469 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,Z7355,Z3602,Z3602⟩⟩,⟨⟨Z987,(R Z5130 u103 103),Z987,Z987⟩,⟨Z2001,(R Z5610 u100 100),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z6765 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,(R Z7539 u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,Z7590,(R u65 Z23 65)⟩,⟨Z1053,Z5179,Z1053,Z1053⟩,⟨Z2115,Z5703,Z2115,Z2115⟩,⟨(R Z3013 u90 90),Z6808,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),Z4296,Z7747,(R u72 (R u70 Z276 70) 72)⟩,⟨(R Z1286 u90 90),Z5292,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,Z6124,Z2319,Z2319⟩,⟨Z3210,Z7100,Z3210,Z3210⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4474 u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1478,(R Z5395 u103 103),Z1478,Z1478⟩,⟨(R Z2504 u80 80),(R Z6354 u88 88),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3420,Z7239,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5067,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5517 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),(R Z6564 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,Z7412,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4170,Z7651,(R u1 Z44 1)⟩,⟨Z1085,Z5202,Z1085,Z1085⟩,⟨Z2144,(R Z5824 u103 103),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z6837 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R Z4338 u103 103),(R Z7792 u118 118),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1303,(R Z5317 u100 100),Z1303,Z1303⟩,⟨Z2352,Z6174,Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z7136,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4568 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1503 32),Z5413,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2534 113),Z6404,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7263 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z925,(R Z5088 u90 90),Z925,Z925⟩,⟨Z1822,(R (R Z5549 u90 90) u100 100),Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z6650,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R Z7472 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4208,Z7689,(R u65 Z116 65)⟩,⟨(R Z1153 u31 31),Z5221,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2172,Z5958,Z2172,Z2172⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z6867 u118 118),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨Z459,(R Z4372 u90 90),Z459,Z459⟩,⟨(R Z1364 u31 31),(R Z5336 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u38 Z2368 38),Z6212,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),(R Z7186 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4652,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1535,(R Z5435 u103 103),Z1535,Z1535⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6454,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3557,(R Z7316 u88 88),Z3557,Z3557⟩⟩,⟨⟨Z967,(R Z5110 u90 90),Z967,Z967⟩,⟨(R u38 Z1930 38),(R Z5576 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6747,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3817,(R Z7521 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4252,(R Z7716 u118 118),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u32 Z1200 32),(R Z5248 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2224 108),Z6006,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),Z7052,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4418 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1395 32),Z5359,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6270,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7214 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4700,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5482 u103 103),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2636 113),Z6510,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7361,Z3616,Z3616⟩⟩,⟨⟨(R u116 Z1006 116),Z5137,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z2032 38),Z5635,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2961,Z6772,Z2961,Z2961⟩,⟨Z3863,(R Z7546 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R Z7632 u118 118),(R u65 Z27 65)⟩,⟨Z1064,Z5185,Z1064,Z1064⟩,⟨Z2122,(R (R Z5767 u100 100) u103 103),Z2122,Z2122⟩,⟨(R Z3017 u90 90),Z6820,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4306,Z7755,(R (R u70 Z298 70) u102 102)⟩,⟨Z1291,Z5297,Z1291,Z1291⟩,⟨Z2328,Z6132,Z2328,Z2328⟩,⟨Z3222,Z7108,Z3222,Z3222⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨Z1483,Z5399,Z1483,Z1483⟩,⟨(R u49 Z2514 49),(R Z6364 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,Z7244,Z3455,Z3455⟩⟩,⟨⟨Z886,Z5073,Z886,Z886⟩,⟨Z1765,(R (R Z5522 u90 90) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6580,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R Z7432 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4184,(R Z7658 u118 118),(R u65 Z65 65)⟩,⟨Z1094,Z5206,Z1094,Z1094⟩,⟨Z2154,Z5840,Z2154,Z2154⟩,⟨Z3071,Z6841,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4346,Z7802,(R u1 Z415 1)⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨(R u38 Z2356 38),Z6186,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),Z7151,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z677,(R Z4580 u100 100),Z677,Z677⟩,⟨Z1510,Z5417,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6418,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R Z7270 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z938,(R Z5094 u103 103),Z938,Z938⟩,⟨Z1871,(R (R Z5562 u90 90) u103 103),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6668 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,(R (R Z7499 u88 88) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4224 u103 103),Z7696,(R u65 Z127 65)⟩,⟨Z1168,(R (R Z5227 u90 90) u103 103),Z1168,Z1168⟩,⟨(R u108 Z2177 108),Z5966,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6879 u118 118),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4384 u90 90) u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1370,Z5340,Z1370,Z1370⟩,⟨Z2380,Z6230,Z2380,Z2380⟩,⟨(R u63 Z3267 63),Z7192,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4660,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5441,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2594,Z6462,Z2594,Z2594⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩,⟨⟨Z972,(R Z5114 u90 90),Z972,Z972⟩,⟨(R u38 Z1941 38),(R Z5582 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2927 49),Z6752,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3829,(R Z7525 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4258 u90 90),(R Z7728 u118 118),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1247,(R (R Z5269 u100 100) u103 103),Z1247,Z1247⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6026,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3182,Z7067,Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4430 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u32 Z1405 32),(R (R Z5374 u100 100) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6292,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z7218,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4716,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2684 116),Z6530,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3620,(R Z7375 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u116 Z1016 116),(R Z5153 u100 100),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2038,Z5643,Z2038,Z2038⟩,⟨Z2978,Z6782,Z2978,Z2978⟩,⟨Z3873,(R (R Z7555 u88 88) u118 118),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7567,(R u1 Z6 1)⟩,⟨Z1032,(R Z5168 u103 103),Z1032,Z1032⟩,⟨(R Z2055 u8 8),(R Z5670 u100 100),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2989,(R Z6796 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4266,Z7735,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1273,(R Z5274 u100 100),Z1273,Z1273⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6108,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3196,(R Z7091 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4452,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),(R Z5379 u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2476 u44 44),Z6310,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3352,Z7228,Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5057,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5504,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2695 116),Z6542,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3652,(R Z7393 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u100 100),Z7642,(R u65 Z32 65)⟩,⟨Z1075,Z5193,Z1075,Z1075⟩,⟨Z2133,(R Z5779 u100 100),Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R Z6827 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4316 u90 90),Z7770,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1296,Z5307,Z1296,Z1296⟩,⟨Z2344,Z6146,Z2344,Z2344⟩,⟨(R Z3228 u118 118),(R Z7126 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4500,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z5405,Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R Z6376 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z7250,Z3465,Z3465⟩⟩,⟨⟨Z906,Z5081,Z906,Z906⟩,⟨Z1788,(R Z5529 u90 90),Z1788,Z1788⟩,⟨(R u38 Z2769 38),Z6608,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3716,Z7444,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,Z7667,(R u65 Z70 65)⟩,⟨(R u70 Z1119 70),(R Z5212 u100 100),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R Z2159 u44 44),Z5858,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6848,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4356,Z7829,(R u65 Z441 65)⟩,⟨Z1343,(R Z5327 u90 90),Z1343,Z1343⟩,⟨Z2361,Z6196,Z2361,Z2361⟩,⟨(R u127 Z3255 127),Z7169,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z4628 u103 103),Z694,Z694⟩,⟨(R u32 Z1515 32),(R Z5424 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2547 49),Z6428,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,Z7282,Z3536,Z3536⟩⟩,⟨⟨Z949,Z5100,Z949,Z949⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5568 u90 90),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2875,(R Z6710 u118 118),Z2875,Z2875⟩,⟨Z3764,(R Z7505 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,Z4236,Z7704,Z141⟩,⟨(R Z1179 u88 88),(R Z5232 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2187,Z5982,Z2187,Z2187⟩,⟨(R u127 Z3151 127),Z7041,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4400 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1387,Z5347,Z1387,Z1387⟩,⟨Z2393,Z6244,Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R Z7203 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4678,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5465 u100 100) u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6486 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3593,(R Z7351 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z981,Z5123,Z981,Z981⟩,⟨Z1983,Z5591,Z1983,Z1983⟩,⟨(R u113 Z2946 113),Z6760,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,(R Z7533 u88 88),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7581,(R u65 Z19 65)⟩,⟨Z1046,Z5174,Z1046,Z1046⟩,⟨Z2084,Z5694,Z2084,Z2084⟩,⟨Z3003,(R Z6800 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z238 65),Z4288,Z7741,(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R Z5288 u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2312,Z6118,Z2312,Z2312⟩,⟨Z3200,Z7097,Z3200,Z3200⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4464,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1465,(R Z5391 u103 103),Z1465,Z1465⟩,⟨(R u108 Z2491 108),(R Z6342 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3412,(R Z7236 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5063 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1723 38),(R Z5514 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6554,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3675,(R Z7402 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4162,Z7646,(R u1 Z38 1)⟩,⟨Z1080,(R Z5198 u100 100),Z1080,Z1080⟩,⟨Z2141,(R Z5786 u100 100),Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z6831,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z4324,(R Z7780 u118 118),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1300,(R Z5313 u90 90),Z1300,Z1300⟩,⟨Z2349,Z6166,Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z7130,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4560 u100 100) u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z5409,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z6398 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z7256,Z3491,Z3491⟩⟩,⟨⟨(R Z915 u90 90),Z5085,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5546 u90 90) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2806,Z6626,Z2806,Z2806⟩,⟨Z3733,Z7454,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,Z7677,(R u1 Z92 1)⟩,⟨Z1133,Z5218,Z1133,Z1133⟩,⟨(R u108 Z2166 108),Z5883,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6859,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R Z5333 u90 90),Z1356,Z1356⟩,⟨(R u38 Z2365 38),Z6206,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),Z7177,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4640 u103 103),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1520,(R Z5430 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2551 49),Z6448,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,(R Z7308 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z964,(R (R Z5107 u90 90) u103 103),Z964,Z964⟩,⟨(R u38 Z1925 38),(R Z5572 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2885 u52 52),Z6740,(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3810,(R Z7514 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4244,Z7711,(R Z165 u12 12)⟩,⟨(R u32 Z1191 32),Z5241,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2217 108),Z5990,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z7046,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4412 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1392,Z5351,Z1392,Z1392⟩,⟨(R Z2398 u102 102),Z6254,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3292 127),(R Z7208 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4692,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1623 32),(R Z5470 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2633 113),Z6498,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7356,Z3613,Z3613⟩⟩,⟨⟨(R Z995 u52 52),Z5132,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2002,(R Z5613 u100 100),Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3859,(R Z7540 u88 88),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4126,Z7596,(R u65 Z24 65)⟩,⟨Z1057,Z5181,Z1057,Z1057⟩,⟨Z2116,Z5704,Z2116,Z2116⟩,⟨(R Z3014 u90 90),Z6817,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),Z4298,Z7748,(R u72 (R u70 Z284 70) 72)⟩,⟨Z1287,Z5294,Z1287,Z1287⟩,⟨Z2321,Z6126,Z2321,Z2321⟩,⟨Z3213,(R Z7105 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4476 u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1479,(R Z5396 u103 103),Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6358 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,Z7240,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5069,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5518 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7424,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4172,Z7653,(R u1 Z45 1)⟩,⟨Z1087,Z5203,Z1087,Z1087⟩,⟨Z2145,(R Z5828 u103 103),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z6838,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4340 u103 103),Z7793,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1304,(R Z5319 u103 103),Z1304,Z1304⟩,⟨(R u38 Z2353 38),(R Z6178 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7138,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4572 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1504 32),Z5414,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,Z7264,Z3498,Z3498⟩⟩,⟨⟨Z926,Z5089,Z926,Z926⟩,⟨Z1825,(R (R Z5550 u90 90) u100 100),Z1825,Z1825⟩,⟨(R u127 Z2834 127),Z6652,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3741,Z7473,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4214 u100 100),Z7690,(R u65 Z117 65)⟩,⟨(R Z1154 u31 31),(R Z5222 u90 90),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2173 108),Z5960,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3113 108),Z6868,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z466,(R Z4374 u90 90),Z466,Z466⟩,⟨(R Z1366 u31 31),(R Z5337 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2375,Z6218,Z2375,Z2375⟩,⟨Z3264,(R Z7188 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u70 Z714 70),Z4654,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1536,Z5436,Z1536,Z1536⟩,⟨(R u113 Z2575 113),Z6456,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3560,(R (R Z7318 u88 88) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z969,(R Z5111 u90 90),Z969,Z969⟩,⟨(R u38 Z1932 38),(R Z5577 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2912,Z6749,Z2912,Z2912⟩,⟨Z3823,(R Z7522 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4254,Z7717,(R u72 Z173 72)⟩,⟨(R Z1205 u8 8),Z5251,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7058,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4419 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,Z5360,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6278,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z7215,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5483 u103 103),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u116 Z2678 116),Z6518,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3617,Z7363,Z3617,Z3617⟩⟩,⟨⟨Z1010,(R (R Z5149 u100 100) u103 103),Z1010,Z1010⟩,⟨(R u38 Z2033 38),Z5636,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2965,Z6775,Z2965,Z2965⟩,⟨Z3864,(R Z7548 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u90 90),Z7633,(R u65 Z28 65)⟩,⟨Z1070,Z5186,Z1070,Z1070⟩,⟨Z2125,(R Z5770 u100 100),Z2125,Z2125⟩,⟨Z3018,Z6821,Z3018,Z3018⟩⟩,⟨⟨Z300,Z4308,Z7758,Z300⟩,⟨Z1292,Z5299,Z1292,Z1292⟩,⟨Z2331,Z6134,Z2331,Z2331⟩,⟨(R Z3224 u118 118),Z7111,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),Z4492,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1490,Z5400,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6366 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,(R Z7246 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z887,(R Z5074 u90 90),Z887,Z887⟩,⟨Z1770,(R Z5525 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2744 113),Z6586,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3704,Z7436,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4186,Z7659,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1097 u6 6),Z5207,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨Z2155,Z5841,Z2155,Z2155⟩,⟨(R (R Z3092 u44 44) u52 52),Z6842,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,Z7804,(R u1 Z426 1)⟩,⟨Z1308,Z5323,Z1308,Z1308⟩,⟨(R u38 Z2357 38),Z6188,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3251 127),Z7154,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z683,(R Z4582 u100 100),Z683,Z683⟩,⟨(R u32 Z1511 32),(R Z5418 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2539 113),Z6420,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3517,Z7271,Z3517,Z3517⟩⟩,⟨⟨Z939,Z5095,Z939,Z939⟩,⟨(R u38 Z1873 38),(R (R Z5564 u90 90) u103 103),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),Z6670,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3760,(R Z7501 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4226,Z7698,(R u65 Z128 65)⟩,⟨Z1171,(R Z5228 u90 90),Z1171,Z1171⟩,⟨(R u108 Z2178 108),Z5970,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3124,Z6880,Z3124,Z3124⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4390 u90 90) u103 103),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1371,(R Z5342 u100 100),Z1371,Z1371⟩,⟨Z2381,Z6232,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7193,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4664,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5444 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2607 49),Z6466,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩,⟨⟨Z973,Z5115,Z973,Z973⟩,⟨(R u38 (R Z1946 u6 6) 38),(R Z5583 u90 90),(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R u49 Z2930 49),Z6753,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3830,(R Z7527 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4259 u90 90),Z7729,(R u1 Z206 1)⟩,⟨Z1248,(R Z5270 u100 100),Z1248,Z1248⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6028,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3188,(R Z7080 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R Z4432 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1407 32),(R Z5375 u100 100),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7220,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),Z4720,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5487 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2686 116),Z6532,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3639,Z7379,Z3639,Z3639⟩⟩,⟨⟨(R Z1017 u88 88),(R Z5154 u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z2041 38),Z5645,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2981,Z6783,Z2981,Z2981⟩,⟨Z3874,(R Z7556 u88 88),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29458 ok29458)
