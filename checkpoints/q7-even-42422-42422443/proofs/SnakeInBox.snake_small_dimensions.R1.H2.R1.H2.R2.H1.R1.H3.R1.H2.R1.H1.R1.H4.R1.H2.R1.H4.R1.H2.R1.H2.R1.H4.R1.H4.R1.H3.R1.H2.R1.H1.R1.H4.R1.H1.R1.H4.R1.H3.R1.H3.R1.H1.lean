import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s32645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 16107044950) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214667) (lf 107759387836424) (lf 5302214667) (lf 5302214667)) (node (lf 141303419314385) (lf 9002893904764476096550) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5033517067) (lf 9663873040) (lf 5033517067) (lf 5033517067)) (node (lf 3020251149) (lf 1004410478975811604) (lf 3020251149) (lf 3020251149)) (node (lf 131955422773392) (lf 882782497342455820) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980599003) (lf 7674728338052042227762) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 16912449560) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 122610311200828) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 8117369114535909539860) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 936856480001851452) (lf 3260681) (lf 3260681))) (node (node (lf 51131384569877) (lf 9298239969427482083368) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416614568) (lf 990873288056143880) (lf 12416614568) (lf 12416614568)) (node (lf 16040911015) (lf 7453313358275015016484) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 936859780415881290) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 1135026961187078234) (lf 15503515783) (lf 15503515783)) (node (lf 5033730061) (lf 1099005860212703240) (lf 5033730061) (lf 5033730061)) (node (lf 16443662547) (lf 7231925411090868355114) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 8855211853688846254096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 1004417077119418404) (lf 95119165653132) (lf 95119165653132)) (node (lf 16443400389) (lf 7674737324360576057356) (lf 16443400389) (lf 16443400389)) (node (lf 68726792364093) (lf 936846586276347954) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836931262867980292) (lf 100066027552796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 1004413780866187334) (lf 101716973625493) (lf 101716973625493)) (node (lf 843811) (lf 936830091722719252) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 1044949469739221052) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 8855364991469339918380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126002723126591642) (lf 91263491948552) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16175145189) (lf 7674728330355460833316) (lf 16175145189) (lf 16175145189)) (node (lf 3162451) (lf 1098992666073202768) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 1335320) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 122608700391432) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802479628) (lf 738667308729532428) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104664576181) (lf 7748515309948968140842) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301723147) (lf 1080943082923098128) (lf 5301723147) (lf 5301723147)) (node (lf 7583637521) (lf 1004423674323501094) (lf 7583637521) (lf 7583637521)) (node (lf 1794139) (lf 990868891083964428) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 1098979471933276216) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 774711500656181288) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 1099000918584492112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 8117477200926966628372) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 891820485607211076) (lf 3309863) (lf 3309863))) (node (node (lf 1826959) (lf 131953475846196) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 1098971775351734280) (lf 565315) (lf 565315)) (node (lf 8389533805) (lf 936838889694953508) (lf 8389533805) (lf 8389533805)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380184383522) (lf 122604942229516) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092016033906830) (lf 9002776796880513089548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393833) (lf 7231952437086679138354) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2214731785) (lf 11543085080) (lf 2214731785) (lf 2214731785)) (node (lf 133603213598867) (lf 1004423675128807474) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321755) (lf 765693304540315668) (lf 6510321755) (lf 6510321755)) (node (lf 8658034801) (lf 909828287046959160) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 9297996775047603634216) (lf 10537361547) (lf 10537361547)) (node (lf 31339772813353) (lf 76969840574472) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638241445) (lf 7453232293481722200100) (lf 15638241445) (lf 15638241445)) (node (lf 3326259) (lf 990899677409542212) (lf 3326259) (lf 3326259))) (node (node (lf 1400995) (lf 12214796342) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1044936275599491080) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958123) (lf 828753594928267302) (lf 1958123) (lf 1958123)) (lf 3342697)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 14630715482) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129207314800843) (lf 111057922768904) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731804368) (lf 9002902911963730853926) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624254603) (lf 6346436645261274316816) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 1004418175557320724) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668770955282) (lf 1044912086343712780) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 882803390747803698) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 138546787385368) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 134155384815676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827035) (lf 828743699323617300) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 1098986069003108412) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 100067101294636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624059232307) (lf 747687700647411720) (lf 67624059232307) (lf 67624059232307)) (node (lf 1908841) (lf 828752498637864996) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 990902975944425546) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1135039055815180400) (lf 2751782949) (lf 2751782949)) (node (lf 6241787973) (lf 6567707499954620760076) (lf 6241787973) (lf 6241787973)) (node (lf 16309182643) (lf 7231952432688632627242) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 9297969740255699828752) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611177100) (lf 90167202013220) (lf 11611177100) (lf 11611177100)) (node (lf 1810581) (lf 7674755338759085572108) (lf 1810581) (lf 1810581)) (node (lf 114852675792886373586534460) (lf 8560280139982768406578) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147925139) (lf 10469769244) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 122608834936902) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1925349) (lf 1098959680723976212) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 115455969345596) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 9298239971626505338924) (lf 221199) (lf 221199)) (node (lf 68723570860077) (lf 936839987327189000) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 9002893903664964468772) (lf 1925227) (lf 1925227)) (node (lf 3359063) (lf 1044956067077619804) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 122609640030216) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 8117306059743079727116) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549813) (lf 9002893906963499352106) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187983) (lf 10469212184) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 122606955495466) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1098955282677858316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 7748515317645549535288) (lf 2105567) (lf 2105567))) (node (node (lf 31337759301641) (lf 9297933724652820332584) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669491) (lf 1044957723861254236) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315726437) (lf 8117504222524730900500) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 8117477227315245695044) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 8855364995867386429492) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 909824986230177800) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630956) (lf 990882085223497764) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3490145))) (node (node (node (lf 22541666164743) (lf 1597536) (lf 22541666164743) (lf 22541666164743)) (node (lf 11611234443) (lf 1004411577950584844) (lf 11611234443) (lf 11611234443)) (node (lf 5436465169) (lf 7674647252368028483596) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950943288) (lf 828760195219259442) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114909770817677) (lf 98962489376792) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 1004410481391730744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869853) (lf 7674611227969055965204) (lf 6241869853) (lf 6241869853)) (node (lf 17249042672) (lf 8560226100085774745656) (lf 17249042672) (lf 17249042672))) (node (node (lf 14698111123) (lf 11275075624) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 936825693675814920) (lf 66524279136297) (lf 66524279136297)) (node (lf 1099005867796758692) (lf 765702100633337892) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522871) (lf 1098986069003436100) (lf 3522871) (lf 3522871))) (node (node (lf 88253503491431971867082756) (lf 113262180548666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027382981) (lf 108856349261832) (lf 14027382981) (lf 14027382981)) (node (lf 1974385) (lf 828753598149492774) (lf 1974385) (lf 1974385)) (lf 3260781)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 16912449632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 1044949469739221000) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 8560226090190170095654) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624369291) (lf 756683908678221840) (lf 13624369291) (lf 13624369291)) (node (lf 4094009357) (lf 1004393987374891044) (lf 4094009357) (lf 4094009357)) (node (lf 1089990970752647314) (lf 7453367388276404027404) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 8117459203021131530290) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 1004417079266902084) (lf 64325524299813) (lf 64325524299813)) (node (lf 12987084341976450695200) (lf 7674674278363839266836) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277077) (lf 108858899480636) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230797) (lf 8855274919476792344620) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124557991190806554) (lf 882795691481792520) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642341) (lf 909817289648865316) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 8117513262709334491216) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 9663963152) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 122604941836296) (lf 7046766631) (lf 7046766631)) (node (lf 6241787917) (lf 7453151215494289850380) (lf 6241787917) (lf 6241787917)) (node (lf 66528306044981) (lf 909820588183748650) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6346382602072256233604) (lf 113259361976336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11409866894) (lf 1004400584578973734) (lf 11409866894) (lf 11409866894)) (node (lf 16443482309) (lf 9002920912068589207564) (lf 16443482309) (lf 16443482309)) (node (lf 1153060609606975708) (lf 9003056040948131495986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147925125) (lf 1080949679992782876) (lf 12147925125) (lf 12147925125)) (node (lf 1098977826827436180) (lf 1004423676739420234) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925351) (lf 8117450179329202356244) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 127550597431356) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 819754094670823476) (lf 1319063) (lf 1319063)) (node (lf 68723570810909) (lf 91266713174024) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266891) (lf 891802893421166628) (lf 8255266891) (lf 8255266891)) (lf 3539287))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 134148203995144) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929432590) (lf 7231871351402665394188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147507) (lf 8560226092389193351210) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171591) (lf 774711497837576216) (lf 1171591) (lf 1171591)) (node (lf 100617462112403) (lf 1099000916034355242) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733373595) (lf 7231862348601457147924) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 9002893914660080746552) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598984) (lf 8855247895680004816936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135801968418983) (lf 127550597431391) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 990873289130475540) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 7748569367438147846212) (lf 3211569) (lf 3211569))) (node (node (lf 10805813393) (lf 1080962874132398132) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 1044932977064558600) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 1098968476817391652) (lf 7584211023) (lf 7584211023)) (lf 3195235))) (node (node (node (lf 9740061028098481635332) (lf 1597560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129204227498123) (lf 1044957718492545036) (lf 129204227498123) (lf 129204227498123)) (node (lf 7584096337) (lf 828739301277106188) (lf 7584096337) (lf 7584096337)) (node (lf 13872528070710125199416) (lf 936846584397135922) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 114359947894926) (lf 1080963973643681816) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339638579237) (lf 122607895412792) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057693) (lf 765693307761541140) (lf 68725987057693) (lf 68725987057693)) (node (lf 3219847) (lf 8560280143281303289912) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 8855364989270316662824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279119897) (lf 76973061799944) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274567) (lf 7305712384087305895972) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 8117504250012521594950) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414894044026257412) (lf 12483231802) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1908935) (lf 120952453562376) (lf 1908935) (lf 1908935)) (node (lf 7584211025) (lf 990883183661121574) (lf 7584211025) (lf 7584211025)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 981897974907617358) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529803) (lf 1044956066809085960) (lf 7315529803) (lf 7315529803)) (node (lf 8255332403) (lf 990883184735125542) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946263563) (lf 94567664025616) (lf 1946263563) (lf 1946263563)) (node (lf 59926403915789) (lf 122606552842276) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728661) (lf 8560172032700990390284) (lf 1728661) (lf 1728661)) (node (lf 70926889558077) (lf 9002920932959310135346) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 83417800140907063963435012) (lf 94568469331996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 1044942872669577284) (lf 101716973740181) (lf 101716973740181)) (node (lf 942181) (lf 9002839851673342902292) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 1044946171204288572) (lf 3424537) (lf 3424537))) (node (node (lf 720662262378037388) (lf 131952938975276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816283967642) (lf 1044925280483049480) (lf 102816283967642) (lf 102816283967642)) (node (lf 13282196222757368004648) (lf 90167201726500) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359055) (lf 990906274479308880) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 927820693310300176) (lf 4630618117) (lf 4630618117)) (node (lf 2751766537) (lf 122607492284424) (lf 2751766537) (lf 2751766537)) (node (lf 7315431437) (lf 8559955859918876213260) (lf 7315431437) (lf 7315431437)) (node (lf 13724918087124272316468) (lf 93465736609834) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 774704907278172292) (lf 9664659472) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130853293572238) (lf 1004411579695415334) (lf 130853293572238) (lf 130853293572238)) (node (lf 65426781003847) (lf 936825695555420172) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056887) (lf 936849882932019256) (lf 1056887) (lf 1056887))) (node (node (lf 1677910023) (lf 1134992876326617116) (lf 1677910023) (lf 1677910023)) (node (lf 65424767508531) (lf 1004418179583852624) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990891) (lf 7674737328758622568468) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 113261777895476) (lf 1269903) (lf 1269903)) (node (lf 95509714816837451367415836) (lf 882798990016725000) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846250155) (lf 909817291930681380) (lf 16846250155) (lf 16846250155)) (lf 3473755))) (node (node (node (lf 2617368583) (lf 13087703092) (lf 2617368583) (lf 2617368583)) (node (lf 127555698237606) (lf 1004393985764278284) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125297862) (lf 6789167508031340363788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 8560280135584721895466) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 1080956277062172696) (lf 1140973577) (lf 1140973577)) (node (lf 133602810945683) (lf 1004410480989077554) (lf 133602810945683) (lf 133602810945683)) (node (lf 9224371956933029675162) (lf 9002749779680795328532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 891813888537444408) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 837761895439482920) (lf 6107144219) (lf 6107144219)) (node (lf 1107986675685277846) (lf 747674506507681800) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7852564517) (lf 1098959680724369428) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 9002947964452679057476) (lf 3195187) (lf 3195187))) (node (node (lf 352291) (lf 113261912113206) (lf 352291) (lf 352291)) (node (lf 56630687948871) (lf 882806686598234120) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 7231925408891845099558) (lf 16175194343) (lf 16175194343)) (lf 3211625))) (node (node (node (lf 2885787659) (lf 113260637192270) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 1004393986301149204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948559) (lf 7674674273965792755724) (lf 16174948559) (lf 16174948559)) (node (lf 8389615675) (lf 97863783120946) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 14630469656) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834773) (lf 122609103093820) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103053766813) (lf 7231925398996240449556) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 9003056044246666379320) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 1080956277062631464) (lf 33537319477269) (lf 33537319477269)) (node (lf 101717040857256) (lf 828743699054886920) (lf 101717040857256) (lf 101717040857256)) (node (lf 16040927463) (lf 801730900873592868) (lf 16040927463) (lf 16040927463)) (node (lf 3309885) (lf 9003002008747719229510) (lf 3309885) (lf 3309885))) (node (node (lf 99517145063557) (lf 131955220676686) (lf 99517145063557) (lf 99517145063557)) (node (lf 1908945) (lf 909834881834975240) (lf 1908945) (lf 1908945)) (node (lf 7584194641) (lf 7453367402570055188518) (lf 7584194641) (lf 7584194641)) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 16912449622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979639883) (lf 1098986069003108360) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541480) (lf 7453376409769309945894) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9597722763) (lf 85771570872336) (lf 9597722763) (lf 9597722763)) (node (lf 7315234859) (lf 1004411578487455764) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 909804095509331980) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 7748515314347014651954) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 119853210615832) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 7248273468) (lf 33538930286629) (lf 33538930286629)) (node (lf 778331) (lf 8560090972305744085012) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 990899676335603772) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 6715425585324827770924) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 1044916484389896200) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 7674674287159932289060) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 9002947967751213940810) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 9298239996915272777818) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628107) (lf 134148204101640) (lf 7315628107) (lf 7315628107)) (node (lf 16443662515) (lf 801734199408476202) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 774698308798349328) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611226276) (lf 1004418176631062564) (lf 11611226276) (lf 11611226276)) (node (lf 14161584277) (lf 8117459182130410602508) (lf 14161584277) (lf 14161584277)) (node (lf 114852675792889672658419804) (lf 9002947954557074407474) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182836931263069331460) (lf 102265050841116) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702591025317) (lf 1004417079401119814) (lf 134702591025317) (lf 134702591025317)) (node (lf 942187) (lf 990873288056471572) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 114356457701436) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489035404) (lf 1080958476085887020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33539064504349) (lf 882796790993436680) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241449) (lf 8117450188125295378468) (lf 15638241449) (lf 15638241449)) (node (lf 3277139) (lf 8560280157574954451026) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074117765) (lf 1597464) (lf 11074117765) (lf 11074117765)) (node (lf 3825541129) (lf 122608834625544) (lf 3825541129) (lf 3825541129)) (node (lf 12249124504285802430476) (lf 7231862344203410636812) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16443662517) (lf 8117450191423830261802) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301723143) (lf 1134986279256850448) (lf 5301723143) (lf 5301723143)) (node (lf 167128720539664) (lf 1044957720237375526) (lf 167128720539664) (lf 167128720539664)) (node (lf 51133398278219) (lf 9003001976861882023948) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 7305793459875714990136) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 774711501327269928) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 1004423677276291154) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1597603) (lf 8560199058696801173524) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 9002902928456405270596) (lf 3162411) (lf 3162411))) (node (node (lf 999887088542466190) (lf 12080578612) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 581699) (lf 828760191729549320) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 9002947946860493013028) (lf 68727060930605) (lf 68727060930605)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 1597526) (lf 13355901063) (lf 13355901063)) (node (lf 10994736873683535806474) (lf 882782497342480396) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1712209) (lf 801717703512834060) (lf 1712209) (lf 1712209)) (node (lf 66528440393785) (lf 7453313365971596410930) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5435957257) (lf 819754091852234776) (lf 5435957257) (lf 5435957257)) (node (lf 6863008549520194945170) (lf 122607492759602) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 7231889370199221420052) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 9002920936257845018680) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 113260972589096) (lf 12550643867) (lf 12550643867)) (node (lf 31339772813337) (lf 882782497342062600) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443547845) (lf 7674593222366639472676) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 9003002007648207601732) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 138550679928886) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 101162317971464) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 7231952430489609371686) (lf 16040911055) (lf 16040911055)) (lf 3178861)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 138553095848026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053962173398212802) (lf 1098989367538040840) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663492304) (lf 7674755353052736733222) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 11476787339) (lf 6641584550441164013584) (lf 11476787339) (lf 11476787339)) (node (lf 4094009381) (lf 1004423673115541524) (lf 4094009381) (lf 4094009381)) (node (lf 16309248211) (lf 76973062193164) (lf 16309248211) (lf 16309248211)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 131949449314328) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864357) (lf 1004411581708681284) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 7231952420594004721684) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 945864778902454332) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 819749695953223724) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 801730896981164040) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642343) (lf 9002839860469435924516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 1044946171472969802) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 122606552866852) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315529797) (lf 666609714691473420) (lf 7315529797) (lf 7315529797)) (node (lf 9224480056519836713138) (lf 8560118005998136262698) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743109) (lf 100065222246416) (lf 95117487743109) (lf 95117487743109)) (node (lf 11476983951) (lf 122606553235492) (lf 11476983951) (lf 11476983951)) (node (lf 2007237) (lf 8117477196528920117260) (lf 2007237) (lf 2007237)) (node (lf 139105067245789) (lf 990889781804892210) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626117) (lf 131951865233436) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296319140) (lf 1099000917913403462) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1990885) (lf 7305793440084505690132) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 1044956066809086012) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 6863008549512073887796) (lf 188431) (lf 188431)) (node (lf 68723570860061) (lf 945847186716147720) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 7453376408669798318116) (lf 7449976939) (lf 7449976939)) (node (lf 3408215) (lf 9003056064037875679324) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 11274616867) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 122610311200776) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435743043599) (lf 8560027917512914272268) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443547829) (lf 8117459198623085019178) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892722831) (lf 981870486713761816) (lf 13892722831) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 1004411579963850794) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 6567779561946705330196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 8117450199120411656248) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 6715425583125804515368) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 122610311331932) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852597349) (lf 8560226080294565445652) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 8560199085085080240196) (lf 3326251) (lf 3326251))) (node (node (lf 2214797329) (lf 1080962874132316212) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 936846584397053960) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 9003001990056021557284) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 16107462768) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772000427) (lf 1004417075508805644) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192783) (lf 8560090967907697573900) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710259515448) (lf 9002839868166017318962) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87970662170764) (lf 1080962874132037656) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 1004411580903374904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 7748398204264028389396) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 936849884811231288) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 131952670539816) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 945832893064773640) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 765702103854563364) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 8117477228414757322822) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044227608610) (lf 119859250413626) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630405) (lf 111055640952840) (lf 1630405) (lf 1630405)) (node (lf 62129856946281) (lf 882796790993616934) (lf 62129856946281) (lf 62129856946281)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 12282306727) (lf 16107110512) (lf 12282306727) (lf 12282306727)) (node (lf 8634058124478159274122) (lf 114356457701384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 936839989206581286) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 8855193839290336739344) (lf 13624500363) (lf 13624500363)) (node (lf 7315365933) (lf 1004396186398179364) (lf 7315365933) (lf 7315365933)) (node (lf 1810643) (lf 7674728317161321299980) (lf 1810643) (lf 1810643)) (node (lf 68727732084845) (lf 891810590002561074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 756690505747988508) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325524299797) (lf 1004418178778546244) (lf 64325524299797) (lf 64325524299797)) (node (lf 106390194929471084095471648) (lf 8117396136133673811988) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293461) (lf 1098987168514752572) (lf 3293461) (lf 3293461))) (node (node (lf 88521223348365) (lf 113261241024556) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 909817289648668680) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642281) (lf 936838887815741476) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 945870278205522000) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 122605478772744) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529741) (lf 7674512144379207122956) (lf 7315529741) (lf 7315529741)) (node (lf 13724936103172250681444) (lf 936842186350624810) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 9664380944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15973302438) (lf 1004403883113906214) (lf 15973302438) (lf 15973302438)) (node (lf 14832672917) (lf 7748569336651822268428) (lf 14832672917) (lf 14832672917)) (node (lf 140754468946140) (lf 1098976173398786098) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 810733704834072708) (lf 981870487116922908) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 1044957722653294666) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990887) (lf 8560172037099036901396) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1099005860212703292) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 8855256909476329340980) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 1098969576328445960) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 7674755351953225105444) (lf 7181262891) (lf 7181262891)) (lf 3359067))) (node (node (node (lf 1543577607) (lf 11543273516) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513444) (lf 134155384815624) (lf 101166412513444) (lf 101166412513444)) (node (lf 114912858300615) (lf 7674593209172499939340) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147495) (lf 936842188229836842) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706439) (lf 810740295393411096) (lf 13892706439) (lf 13892706439)) (node (lf 133602945179827) (lf 97860763222066) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 7674584206371291693076) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 7453376419664914595896) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345582600) (lf 9297969753449839362088) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135801968320663) (lf 127558314983528) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 9003001981259928535060) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 8117504248913009967172) (lf 3244337) (lf 3244337))) (node (node (lf 10805805200) (lf 1135006070466150452) (lf 10805805200) (lf 10805805200)) (node (lf 1459221259480481796) (lf 97863783038984) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927759) (lf 765703200144965670) (lf 7449927759) (lf 7449927759)) (lf 3309923))) (node (node (node (lf 9740061028098951421958) (lf 16912449571) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12550758539) (lf 122604942622732) (lf 12550758539) (lf 12550758539)) (node (lf 6510223377) (lf 7231952416195958210572) (lf 6510223377) (lf 6510223377)) (node (lf 8389615731) (lf 945853783786094642) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 12482723864) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1099000916973879352) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369885) (lf 9002776801278559600660) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 990893080339775544) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1080956277062549544) (lf 1286173) (lf 1286173)) (node (lf 66524279021593) (lf 1098955282677071880) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274535) (lf 7674647265562168016932) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 8560226107782356140102) (lf 3522875) (lf 3522875))) (node (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712325) (lf 127550328635400) (lf 1712325) (lf 1712325)) (node (lf 70926084186217) (lf 1044926379994873894) (lf 70926084186217) (lf 70926084186217)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 127004935774343) (lf 1080977167783559246) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436432397) (lf 120953527566344) (lf 5436432397) (lf 5436432397)) (node (lf 7718199347) (lf 1044926380263669798) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946296333) (lf 7600833256674315042832) (lf 1946296333) (lf 1946296333)) (node (lf 59927477723149) (lf 1004410480049553444) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832787653) (lf 882782500026875916) (lf 14832787653) (lf 14832787653)) (node (lf 68727329366109) (lf 7748569357542543196210) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 98966515908636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702591025331) (lf 1044957722250641476) (lf 134702591025331) (lf 134702591025331)) (node (lf 876647) (lf 882786895388966932) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 111057922768956) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 11543707692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 137451504287914) (lf 90167201529864) (lf 137451504287914) (lf 137451504287914)) (node (lf 13282196226605860028456) (lf 1098968476816998436) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457359) (lf 9003002014245277368400) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 927831143100301328) (lf 2483200005) (lf 2483200005)) (node (lf 7046766629) (lf 122607894986760) (lf 7046766629) (lf 7046766629)) (node (lf 7315628045) (lf 666609717912698892) (lf 7315628045) (lf 7315628045)) (node (lf 13724936101522781798452) (lf 7305793452179133595690) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 774704907479523460) (lf 138548129792016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3020234769) (lf 1004413778718703654) (lf 3020234769) (lf 3020234769)) (node (lf 47834326425623) (lf 9002947933666353479692) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007735) (lf 990893079265771576) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 9298239962830412316700) (lf 3691192343) (lf 3691192343)) (node (lf 30239992635415) (lf 1004423677142073424) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 891794097328144404) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 7748524331441874059332) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 12080300084) (lf 1826971) (lf 1826971)) (node (lf 11658900734476825231388) (lf 936842186350477320) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 15772246187) (lf 7748569349845961801764) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (node (lf 127555698237604) (lf 1004400582834143244) (lf 127555698237604) (lf 127555698237604)) (node (lf 8191291231262545068174) (lf 765688906493804556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880247) (lf 1044928579286925354) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140957193) (lf 92367030124568) (lf 1140957193) (lf 1140957193)) (node (lf 102816619585683) (lf 1004411580500721714) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 747678906030800916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 7674755362948341383224) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107127819) (lf 837761896110571560) (lf 6107127819) (lf 6107127819)) (node (lf 1107986675685179542) (lf 765688905285599240) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 8560235113882099269700) (lf 3227955) (lf 3227955))) (node (node (lf 417827) (lf 119858981978166) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 909828284765110280) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194319) (lf 8560090982201348735014) (lf 16175194319) (lf 16175194319)) (lf 3228009))) (node (node (node (lf 5033271307) (lf 1080977171206242382) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 1004400583371014164) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 8117396131735627300876) (lf 14027448465) (lf 14027448465)) (node (lf 8255135803) (lf 1098976173398392882) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 786456) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299827) (lf 115455096930364) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980353181) (lf 7453286327881157722132) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1098979471933669432) (lf 3326211) (lf 3326211))) (node (node (lf 51129505521685) (lf 92367030583336) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416630964) (lf 81367887151112) (lf 12416630964) (lf 12416630964)) (node (lf 16577798375) (lf 9002812838871671652388) (lf 16577798375) (lf 16577798375)) (node (lf 3326269) (lf 1044943972449714246) (lf 3326269) (lf 3326269))) (node (node (lf 125906229469349) (lf 13825409102) (lf 125906229469349) (lf 125906229469349)) (node (lf 127557309087940) (lf 936856480001851400) (lf 127557309087940) (lf 127557309087940)) (node (lf 8657969257) (lf 7674728331454972461094) (lf 8657969257) (lf 8657969257)) (lf 3195253))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 14630518874) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829174300683) (lf 936859778536783880) (lf 58829174300683) (lf 58829174300683)) (node (lf 132507124957392) (lf 7674737338654227218470) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403029131) (lf 8855139796094808195088) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 1004413777510744084) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668972421186) (lf 936825693676208140) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 8117450195821876772914) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 1135026961187029016) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 7248535612) (lf 33538930286613) (lf 33538930286613)) (node (lf 778327) (lf 801722104780570644) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 1044942872669356092) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 98967589650476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 81371108376584) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 8117396144929766834212) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 8560235117180634153034) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1135039055815114848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738765) (lf 6124985642184786214924) (lf 6241738765) (lf 6241738765)) (node (lf 16577880243) (lf 9002812842170206535722) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743115) (lf 6715425569931664982032) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119165653132) (lf 1004423674189283364) (lf 95119165653132) (lf 95119165653132)) (node (lf 1810629) (lf 891789699281633292) (lf 1810629) (lf 1810629)) (node (lf 114852675792889672658288700) (lf 8560235103986494619698) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339626131) (lf 113260167282716) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 1004418178912763974) (lf 134702591025301) (lf 134702591025301)) (node (lf 106994141370981130044981282) (lf 1044916484390223892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1098992666072973372) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 1135001672419639340) (lf 270351) (lf 270351)) (node (lf 68723570860085) (lf 891803990382395400) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175145129) (lf 8560172045895129923620) (lf 16175145129) (lf 16175145129)) (node (lf 3293523) (lf 1044950569519480914) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (node (lf 7046897705) (lf 122609103093768) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 7453223273088327909388) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 8560172049193664806954) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 9298239956233342550032) (lf 9731956875) (lf 9731956875)) (node (lf 167133283975208) (lf 122606687453222) (lf 167133283975208) (lf 167133283975208)) (node (lf 51133398278171) (lf 1044912086612508684) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105591) (lf 7453367412465659838520) (lf 2105591) (lf 2105591))) (node (node (lf 100065692762246) (lf 8855211866882985787432) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107957927) (lf 122609640243282) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 909808495837659156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 7674755369545411149892) (lf 3195179) (lf 3195179))) (node (node (lf 2214830105) (lf 138550545711156) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 97860561813512) (lf 614467) (lf 614467)) (node (lf 7584194605) (lf 945846088949710884) (lf 7584194605) (lf 7584194605)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 14631329882) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 882782499154460684) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223439) (lf 7231925394598193938444) (lf 6510223439) (lf 6510223439)) (node (lf 70926621122665) (lf 7674674294856513683506) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82209907356971112272592904) (lf 837768490630152216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8929061901273753084066) (lf 1099000916571226162) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 7305676346494193844244) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 7748569360841078079544) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 11274993704) (lf 14698127515) (lf 14698127515)) (node (lf 66524279136309) (lf 891789696731021320) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 1044942872938086468) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 1080963973643943990) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 1098979471933243400) (lf 13893165191) (lf 13893165191)) (node (lf 1958119) (lf 7674674288259443916838) (lf 1958119) (lf 1958119)) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 16107044960) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 945870276460675080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 909818391442309158) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 6862945479326081286160) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 122605479493652) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 1098955282677465100) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 7453376416366379712562) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 6641584557038233780252) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 1004413780731969604) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695248) (lf 7305739396888977145876) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178773) (lf 990900775847247932) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 819749696624312364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 828752495148040200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243881) (lf 882795691481989156) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162439) (lf 9003056054142271029322) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 774698305241579536) (lf 872488965) (lf 872488965)) (node (lf 3825541159) (lf 122606687084582) (lf 3825541159) (lf 3825541159)) (node (lf 5436383245) (lf 7231790286609372577804) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 828755797172748330) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 102264245534736) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040419495) (lf 1099000915631702052) (lf 16040419495) (lf 16040419495)) (node (lf 1613973) (lf 8560199054298754662412) (lf 1613973) (lf 1613973)) (node (lf 141304224719069) (lf 9003001997752602951730) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312389) (lf 10469965852) (lf 10537312389) (lf 10537312389)) (node (lf 1098979476296319124) (lf 1004417079669555274) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1876163) (lf 7453367392674450538516) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 120953527566396) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 100067638165556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33538661785629) (lf 990883183660941320) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 7748524313849688014884) (lf 7315742795) (lf 7315742795)) (node (lf 3424599) (lf 1098999263142969436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 882795696851353733) (lf 11275624488) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 128104447402149) (lf 14966161416) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 738667311950757900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513980596) (lf 909820590465564714) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171595) (lf 85768349646872) (lf 1171595) (lf 1171595)) (node (lf 92487031319405306755432466) (lf 1004423674591936554) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439179) (lf 6789140490831622602772) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 8560172056890246201400) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 98967321215016) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 1099000919389798492) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258181) (lf 936830093601931284) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 909834884116725828) (lf 3391789) (lf 3391789))) (node (node (lf 6509830169) (lf 981883681256456244) (lf 6509830169) (lf 6509830169)) (node (lf 1663171) (lf 945853783786012680) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 1044925280752042020) (lf 7584211051) (lf 7584211051)) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 16107724912) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431499) (lf 1004418175020449804) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412305) (lf 801717706734059532) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466164280) (lf 882803388063383602) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 936836693155233932) (lf 1135006070465789976) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1482805) (lf 1004418177973239864) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 8117333085738890510356) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 9002947957855609290808) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 11275272232) (lf 14698111115) (lf 14698111115)) (node (lf 31339638497305) (lf 990868890009567240) (lf 31339638497305) (lf 31339638497305)) (node (lf 7449944167) (lf 6789203550022498926628) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 909835983628353606) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 12483035194) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712327) (lf 114354578489352) (lf 1712327) (lf 1712327)) (node (lf 7584211053) (lf 909818389160493094) (lf 7584211053) (lf 7584211053)) (lf 3211631)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 138554572243056) (lf 11342766215) (lf 11342766215)) (node (lf 5436432453) (lf 1098992666072973320) (lf 5436432453) (lf 5436432453)) (node (lf 7852679219) (lf 9002947947960004640806) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 9297915697060171284496) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 1004400584444756004) (lf 7315234829) (lf 7315234829)) (node (lf 1728709) (lf 7748515293456293724172) (lf 1728709) (lf 1728709)) (node (lf 68727732084797) (lf 9002902918560800620594) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 29138736029715) (lf 8855193845887406506012) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 1004423676336767044) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450596896) (lf 8560117993903508357140) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326229) (lf 936859778536783932) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682637) (lf 11543429164) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001260109995) (lf 936838887815544840) (lf 138001260109995) (lf 138001260109995)) (node (lf 108807751488355205487820840) (lf 990882084149493796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375437) (lf 9002956978249003581520) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 9664225296) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 122606552645640) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628101) (lf 7748299120674179547148) (lf 7315628101) (lf 7315628101)) (node (lf 112434676557187077582389300) (lf 990885382684377130) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 774698310208405636) (lf 9664462864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15973302414) (lf 122606687060006) (lf 15973302414) (lf 15973302414)) (node (lf 16443482261) (lf 8117504218126684389388) (lf 16443482261) (lf 16443482261)) (node (lf 139105000128732) (lf 882806686598266936) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1237015) (lf 9298140883638609985564) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 122609103372362) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 882786898073387028) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 134148204101692) (lf 3309861) (lf 3309861))) (node (node (lf 1826977) (lf 9297978767246163886132) (lf 1826977) (lf 1826977)) (node (lf 11658900734477227950124) (lf 828755793682972680) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16040943819) (lf 8117477209723059650596) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 1004384090159480844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405666967755) (lf 8560036924712169029644) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147479) (lf 9002947950159027896362) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695887) (lf 837761893560287256) (lf 1695887) (lf 1695887)) (node (lf 102816485367955) (lf 97862910705714) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 8560027921910960783380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 7674737348549831868472) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (node (lf 828762948696850582) (lf 134155384815724) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7315693605) (lf 1044916484659019796) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 8560226106682844512324) (lf 3326257) (lf 3326257))) (node (node (lf 303139) (lf 102266795671606) (lf 303139) (lf 303139)) (node (lf 1876165) (lf 1098976173398310920) (lf 1876165) (lf 1876165)) (node (lf 13503521126143666995278) (lf 8560054953404329705510) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3342691))) (node (node (node (lf 9740061028098951421956) (lf 16912449603) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15772115115) (lf 1099000914021089292) (lf 15772115115) (lf 15772115115)) (node (lf 7583965201) (lf 7305739392490930634764) (lf 7583965201) (lf 7583965201)) (node (lf 8389615723) (lf 990889780730888242) (lf 8389615723) (lf 8389615723))) (node (node (lf 1812111379) (lf 13825064984) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864371) (lf 122608700391484) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353243) (lf 6789203541226405904404) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 9003002001051137835064) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025429) (lf 981877084186689576) (lf 33537051025429) (lf 33537051025429)) (node (lf 101717107974313) (lf 738671705165299720) (lf 101717107974313) (lf 101717107974313)) (node (lf 7986798663) (lf 8117369123332002562084) (lf 7986798663) (lf 7986798663)) (node (lf 3178813) (lf 9002947965552190685254) (lf 3178813) (lf 3178813))) (node (node (lf 95119098552453) (lf 119860592590926) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077637) (lf 7248248840) (lf 15638077637) (lf 15638077637)) (node (lf 62129722695761) (lf 91266713354278) (lf 62129722695761) (lf 62129722695761)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 119853210615894) (lf 12282290311) (lf 12282290311)) (node (lf 6241738821) (lf 1098999263142838280) (lf 6241738821) (lf 6241738821)) (node (lf 16577896691) (lf 9003056034351061729318) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020038157) (lf 774698306516647952) (lf 3020038157) (lf 3020038157)) (node (lf 90673421238057828838834188) (lf 1004411579561197604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443482323) (lf 9002893890470824935436) (lf 16443482323) (lf 16443482323)) (node (lf 68727329366077) (lf 8117504239017405317170) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836931263069331474) (lf 810733701276532764) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 99517816152213) (lf 122608700719172) (lf 99517816152213) (lf 99517816152213)) (node (lf 942183) (lf 891794094777925652) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 1098989367538040892) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084564) (lf 138550008840236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 137451504287898) (lf 765703198936973320) (lf 137451504287898) (lf 137451504287898)) (node (lf 16175145191) (lf 7305793448880598712356) (lf 16175145191) (lf 16175145191)) (node (lf 3490127) (lf 1044949470007853136) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630683653) (lf 89619862126608) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 6375833608) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802479684) (lf 9002677717688710758412) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13724936103172250566708) (lf 7453367404769078444074) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1171471) (lf 927820694518611984) (lf 1171471) (lf 1171471)) (node (lf 7583670313) (lf 1004417077253636134) (lf 7583670313) (lf 7583670313)) (node (lf 12618104422856248672278) (lf 8560235083095773691916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 1044936275599523896) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 1134992876326813724) (lf 5838675991) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 1044957723055947856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925283) (lf 9002902902068126203924) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 8117459212916736180292) (lf 3227943) (lf 3227943))) (node (node (lf 1237135) (lf 119858847760436) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 990885382684229640) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 8117504231320823922724) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 1004403881369075724) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 7231889365801174908940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 1098971775352274986) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 1134999473395925016) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 1004413779524010034) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 747678909252026388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 8117477220718175928376) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 8855274917277769089064) (lf 6107389979) (lf 6107389979)) (node (lf 1107986125593821334) (lf 801717702841434120) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443580645) (lf 747687702123823140) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 9002956971651933814852) (lf 3277107) (lf 3277107))) (node (node (lf 1351843) (lf 12214599734) (lf 1351843) (lf 1351843)) (node (lf 12027664488512300269574) (lf 936849882931986440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974511) (lf 801732000385220646) (lf 1974511) (lf 1974511)) (lf 3260777))) (node (node (node (lf 2885804043) (lf 702640708586242064) (lf 2885804043) (lf 2885804043)) (node (lf 3020251173) (lf 1004403881905946644) (lf 3020251173) (lf 3020251173)) (node (lf 132505178595473) (lf 8560117989505461846028) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980599027) (lf 7305793456577180106802) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 16107044888) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 122609640030268) (lf 29140480991253) (lf 29140480991253)) (node (lf 138553297944732) (lf 7674647256766074994708) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178761) (lf 891820483057057852) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 1134999473396383784) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717040857256) (lf 882786895388639240) (lf 101717040857256) (lf 101717040857256)) (node (lf 15638257863) (lf 828752495416639524) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 8117504252211544850506) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130181) (lf 138552290541646) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663051) (lf 990899676335603720) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 8560172046994641551398) (lf 7584161873) (lf 7584161873)) (lf 3228021))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 131956025983066) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979607051) (lf 1044946171204288520) (lf 58829979607051) (lf 58829979607051)) (node (lf 140753663541456) (lf 891803992932794406) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476770955) (lf 9297861653864642740240) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 1004417076045676564) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512451469747699730) (lf 990868890009960460) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 8560172053591711318066) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 8053850136) (lf 14161207443) (lf 14161207443)) (node (lf 64325524332597) (lf 14966161468) (lf 64325524332597) (lf 64325524332597)) (node (lf 778319) (lf 9002812830075578630164) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 107759387836476) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 810742497369554988) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064487963) (lf 1098959680723648520) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076870068535266164902) (lf 8560118002699601379364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 8560280153176907939914) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 138546787582048) (lf 1384489) (lf 1384489)) (node (lf 7315480589) (lf 6272559594774731063308) (lf 7315480589) (lf 7315480589)) (node (lf 16846315699) (lf 828755793951522858) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049483) (lf 98965710602256) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611226252) (lf 90167201751076) (lf 11611226252) (lf 11611226252)) (node (lf 2007261) (lf 9002902897670079692812) (lf 2007261) (lf 2007261)) (node (lf 114852675792889672121417788) (lf 945853785531105330) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 10469687324) (lf 10537312403) (lf 10537312403)) (node (lf 134702322458773) (lf 1004423676470984774) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892581) (lf 81371108704276) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1044950569250865212) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 1080958476622889004) (lf 221207) (lf 221207)) (node (lf 33539064438813) (lf 909818389160312840) (lf 33539064438813) (lf 33539064438813)) (node (lf 1080992019110461608) (lf 882795694166409252) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342675) (lf 1098993765584830546) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (node (lf 7046766601) (lf 122609505796104) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139655) (lf 7674584201973245181964) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664461493) (lf 882798992701292586) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956871) (lf 810733698323546136) (lf 9731956871) (lf 9731956871)) (node (lf 1369155862324903952) (lf 1099000915765919782) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 67626072694811) (lf 9003056020057410568204) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105583) (lf 7674728341350577111096) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 774711502937882664) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 1099000918718709842) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 9002920916466635718676) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 7748542345840383574084) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 927840485727911988) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 882803388063301640) (lf 680003) (lf 680003)) (node (lf 8389500973) (lf 8560280132286187012132) (lf 8389500973) (lf 8389500973)) (lf 3473761))) (node (node (node (lf 891803995751956615) (lf 1335392) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12550774955) (lf 1004410478438940684) (lf 12550774955) (lf 12550774955)) (node (lf 7583965263) (lf 7305712370893166362636) (lf 7583965263) (lf 7583965263)) (node (lf 66528306077753) (lf 8560118010396182773810) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059469) (lf 12080021528) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 122607895019576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369947) (lf 7453250299084138692628) (lf 8389369947) (lf 8389369947)) (node (lf 17249050865) (lf 8117504242315940200504) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 119858042454056) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 909804095508938760) (lf 31339772715033) (lf 31339772715033)) (node (lf 15369543845) (lf 747687705345048612) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 9003056050843736145988) (lf 3506487) (lf 3506487))) (node (node (lf 29140078370853) (lf 1080963974181027894) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 107756703416328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958095) (lf 8560118003799113007142) (lf 1958095) (lf 1958095)) (lf 3244397)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 983136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1053955576127045770) (lf 990906273405468680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986913395) (lf 8117504232420335550502) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 92368640737296) (lf 11476885643) (lf 11476885643)) (node (lf 7315234853) (lf 1099000914557960212) (lf 7315234853) (lf 7315234853)) (node (lf 16309182611) (lf 7305793435686459179020) (lf 16309182611) (lf 16309182611)) (node (lf 9298289549712696230074) (lf 7748524321546269409330) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 6862945485923151052828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 936856480001851455) (lf 33538661720085) (lf 33538661720085)) (node (lf 12986944728738600452128) (lf 7453313349478921994260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195157) (lf 1044943972181000252) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 90163980304392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500754985) (lf 891802890870947876) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 1098989367538319434) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 810727101253836816) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 122608834625599) (lf 2751782921) (lf 2751782921)) (node (lf 7315628113) (lf 7305577262904345001996) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867061) (lf 882798990016872490) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95118293049477) (lf 8855274904083629555728) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040419471) (lf 1004396186532397094) (lf 16040419471) (lf 16040419471)) (node (lf 2007189) (lf 909804097791148044) (lf 2007189) (lf 2007189)) (node (lf 140754468946164) (lf 1044932977333436466) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12147990677) (lf 138548935098396) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 1004418179181199434) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876131) (lf 7674728321559367811092) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1098999263142838332) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 819754093999734836) (lf 1319067) (lf 1319067)) (node (lf 68723570810925) (lf 1044926379994693640) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 8117459195324550135844) (lf 7315742763) (lf 7315742763)) (node (lf 3490135) (lf 1099005860212736104) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 134148203733000) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 747674507984289804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 8117504234619358806058) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 1134992876326060056) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 122606955888682) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139083) (lf 738671706776043540) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 882806689282687032) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598996) (lf 810740298346299432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 100617327796375) (lf 127550597431359) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 9002947938064399990804) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 9002920942854914785348) (lf 3178801) (lf 3178801))) (node (node (lf 6509830161) (lf 9298140896832749518900) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 990889780730806280) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 9003056033251550101540) (lf 7584211047) (lf 7584211047)) (lf 3162467))) (node (node (node (lf 9740061023700435124228) (lf 1335416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 1004423672578670604) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434513) (lf 9002812825677532119052) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259417144) (lf 891810587452342322) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 114358941237388) (lf 12214255640) (lf 114358941237388) (lf 114358941237388)) (node (lf 33538930286643) (lf 1004423675531460664) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321693) (lf 8560054943508725055508) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 8560235107285029503032) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 138549740404776) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119913) (lf 1044912086343319560) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986815079) (lf 801730897652367396) (lf 7986815079) (lf 7986815079)) (node (lf 3440955) (lf 9002920943954426413126) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 131953878499386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077639) (lf 115454224334856) (lf 15638077639) (lf 15638077639)) (node (lf 7584211049) (lf 936839987327369254) (lf 7584211049) (lf 7584211049)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 16912449656) (lf 15503532199) (lf 15503532199)) (node (lf 6241787979) (lf 1098993765584617480) (lf 6241787979) (lf 6241787979)) (node (lf 8255332435) (lf 8560280133385698639910) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 6715389541134645952528) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 1004403882979688484) (lf 59927477723173) (lf 59927477723173)) (node (lf 2007251) (lf 8117450174931155845132) (lf 2007251) (lf 2007251)) (node (lf 70926889558125) (lf 909824988512075826) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 29139004497941) (lf 9297915703657241051164) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 1044942872669356095) (lf 101716973740197) (lf 101716973740197)) (node (lf 843877) (lf 828743702544842772) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 990902974870536252) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 11543511084) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109979) (lf 990882084149297160) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282160193960349040680) (lf 1044925280483246116) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391821) (lf 8560280156475442823248) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 13087408144) (lf 2483134469) (lf 2483134469)) (node (lf 3825541157) (lf 122606686879752) (lf 3825541157) (lf 3825541157)) (node (lf 6241689613) (lf 8117234002149041668108) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250681396) (lf 1044928579018129450) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 774704907479523466) (lf 131951059927056) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15973269646) (lf 1004410480183771174) (lf 15973269646) (lf 15973269646)) (node (lf 1098999269451923604) (lf 8560226075896518934540) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140754468896988) (lf 909828284765143096) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1677910035) (lf 85769960816668) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796951) (lf 1099000918181838922) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892515) (lf 9002893894868871446548) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 7453376426261984362564) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 102266661453876) (lf 1269911) (lf 1269911)) (node (lf 11658900734477227950108) (lf 93462515236872) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846250187) (lf 8560199067492894195748) (lf 16846250187) (lf 16846250187)) (lf 3440987))) (node (node (node (lf 4764803079) (lf 1135001672419401772) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580068) (lf 1004392886252634124) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912858300559) (lf 747674511205515276) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 945849387484594218) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 11274616856) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 122607492366386) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191345281055680184474) (lf 738671709997269012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058960071049438) (lf 8117459206319666413624) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 3959660571) (lf 102265856147496) (lf 3959660571) (lf 3959660571)) (node (lf 1107986675685277862) (lf 666609712007053320) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7852564549) (lf 9003056024455457079316) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 936856481880997956) (lf 3162419) (lf 3162419))) (node (node (lf 319523) (lf 837769592020877366) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 101159096745992) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 765703203366191142) (lf 16175194347) (lf 16175194347)) (lf 3178857))) (node (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 1004392886789505044) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192721) (lf 7453313345080875483148) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615707) (lf 1044932977064640562) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 704536) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 122608834625596) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832853149) (lf 801722101559345172) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1044936275868319800) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069845) (lf 9298140890235679752232) (lf 51129237069845) (lf 51129237069845)) (node (lf 101717040857256) (lf 801722100888010760) (lf 101717040857256) (lf 101717040857256)) (node (lf 6912794663) (lf 8560090981101837107236) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 990900776921169990) (lf 3277117) (lf 3277117))) (node (node (lf 125905692598437) (lf 13825212494) (lf 125905692598437) (lf 125905692598437)) (node (lf 1908933) (lf 134148203708424) (lf 1908933) (lf 1908933)) (node (lf 7584194665) (lf 7305793449980110340134) (lf 7584194665) (lf 7584194665)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 131949449314390) (lf 15503646887) (lf 15503646887)) (node (lf 7315480645) (lf 127550597431304) (lf 7315480645) (lf 7315480645)) (node (lf 16846332147) (lf 1098969576329019430) (lf 16846332147) (lf 16846332147))) (node (node (lf 3020136461) (lf 774698307187736592) (lf 3020136461) (lf 3020136461)) (node (lf 95119232770189) (lf 1004413778584485924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832787605) (lf 7453376395475658784780) (lf 14832787605) (lf 14832787605)) (node (lf 68727329235005) (lf 8560226096787239862322) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836929063844724740) (lf 9297969746852769595420) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 1099000917779185732) (lf 134702322573477) (lf 134702322573477)) (node (lf 843843) (lf 909808493555843092) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 990906273405468732) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084556) (lf 927836087681400876) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451504222362) (lf 828753594659684360) (lf 137451504222362) (lf 137451504222362)) (node (lf 15638257833) (lf 7453367401470543560740) (lf 15638257833) (lf 15638257833)) (node (lf 3539279) (lf 9003056057440805912656) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 1080953530431176720) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 14965768200) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052440094292082700) (lf 6272631652368769122316) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16980549875) (lf 7674728333653995716650) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 8855364976076177129488) (lf 5301739535) (lf 5301739535)) (node (lf 7583670289) (lf 1004418176765280294) (lf 7583670289) (lf 7583670289)) (node (lf 12618104422856248573974) (lf 8560280119092047478796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974959) (lf 101162318004280) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 94569274638376) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 122609506025552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 7674755343157132083220) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 8560181070686570725444) (lf 3260711) (lf 3260711))) (node (node (lf 1826967) (lf 12080382004) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 93465736462344) (lf 516151) (lf 516151)) (node (lf 7584194667) (lf 8560226089090658467876) (lf 7584194667) (lf 7584194667)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 13355835527) (lf 13355835527)) (node (lf 10994520700901422022666) (lf 76972189777932) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125265038) (lf 765688909715030028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 135805928259766) (lf 828760191998033970) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5435957261) (lf 810742494416699416) (lf 5435957261) (lf 5435957261)) (node (lf 133602945163411) (lf 1004417078058942514) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 6567806583544469602324) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 8560199078488010473528) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 837761897721184296) (lf 10537361555) (lf 10537361555)) (node (lf 1515577) (lf 828739301008310280) (lf 1515577) (lf 1515577)) (node (lf 15638241477) (lf 7231871364596804927524) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 8560280149878373056580) (lf 3309875) (lf 3309875))) (node (node (lf 1368227) (lf 131953610063926) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 990893079265738760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 9002812839971183280166) (lf 16040943823) (lf 16040943823)) (lf 3309929))) (node (node (node (lf 5033287691) (lf 774698303697911824) (lf 5033287691) (lf 5033287691)) (node (lf 4094009387) (lf 122605479100436) (lf 4094009387) (lf 4094009387)) (node (lf 16174948497) (lf 828739304498331660) (lf 16174948497) (lf 16174948497)) (node (lf 16980599019) (lf 7453367409167124955186) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 983064) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 120952655151164) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826911) (lf 7748434233061047418900) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 909834881834975292) (lf 3211529) (lf 3211529))) (node (node (lf 51129237020685) (lf 1080956277599633448) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416630952) (lf 936830091722391560) (lf 12416630952) (lf 12416630952)) (node (lf 15638257831) (lf 7231952429390097743908) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 8560226109981379395658) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 786518) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107553867) (lf 1044942872669356040) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991999184976) (lf 882796793678037030) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p32645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c112427983c209e2171c1e305c50b9e0f182e689230f3c24842eb83c60baa172c1e305c90ba60f182e887cf0f2c1f3440f879a103a208c3cd0821137628484dc89b3142426c44d78a12135a26dc50909b53f1e1e68fc6a12b0f2c860454383c24252010c543004141a62b29068a0ff077483f500183be400286fc55d0c9943761f980eea1b703dc1659071024143660a790d78f8a1c6640587188b0308942c082b4a1ab00f41e950d38242434683c83d2a19f03e48564049809204ca3d7c7cb0f5d1d964058764a19b177430150cb8c7243261e990c78f122002862c0f72159430e3898800a18301942c283e6a17f0344066802887a70f041e950bd803214b405d4fb982d63ee285dc2bb057a22da85cc0c9201542de0ee857f20ba004c11247238efe1c8a2ecc6830735145628085148baf17642eb8544a16b1f14404c80b101142c685888d706d62552858c37306d223ba5c0d0b1170206040c18b5697032e040be8b6ca16715fc2d350b196f62d840bf8bf09963107c21c8cb0a0ef159c83b50af8eae1e02856c3c1007a047c83c83d2a15342a447f45358a6a24b2855c6e70d5d427e1e685bb0a8914d684f899a804314d401082248e971df43a550a992da0d9c4f050a785d64296014827302d60e7a851c5830b021b5a850c26707350b2e0ed82caa13f0e9c4f8509d8d060e720d1c6e70345426e03890998fbe1c0e3df8702a12f1a0c1cf50958b76024c13c50938db618bc3524c5ba126316c1418c8aa1270a4c13f8c5e9f9f0a447e750918a9a1662847c2b3211b17942f08544a113076403c8264995732ac8448c97083e3302844ccab2112107464d508b8a9a0f4a844c423195732bc65584351921037e06f80e316bd421e7e99087135a0dac4e150879fa6239a842c04702653156123822f18a92ec65d88231183d420e21284211ec142060ec808104c91e263df8788a0ff159c0258208a0fb159432647138f7e1c4a83dc0430405082e021820aa0f31e2c38ac77d0e2941de02580baa0eb10d421b8b709fb716147ed50738a021b9423b85128d6f02b405386b700ba00a2834c1dd064e41a2814c551006240a2838c7570e1941be1e5850b07cd41b604082628eaf20443ab49a58b8a17044d2506b83ba0c84834c0470411419e06580eca0cb41942ac85551ed141966d385511b51418e8318f570aae3e82831c5510aa63d62830c10d09210d061df8340a0bf1bfc3c1505d8ac202ea82dc3cb00be03541f350438796142c8218abca0b300a47ef82df06b1415e2b09055853e414e02180baa0a30224206504f82ca0584206504d8f8619f640c871e840f19fc33e85448177077410340b7816e005405d50478112103a7edc1df1fb532a66548f57208e3d12654cca90842107c65c4ca99f0210e4654504b84563702602cbfb1826107c602504982b2132a823c427083e324a22ec50b01aa1172822c0890821410e03283e6a0831a1424584d8a07f2fec609843916d140f681e8f57086e32e281ec4350876324a81dccb51f3210e47a940ef819203ba3e4c7cb0f9140e60208ffb0051068e2eb86d6834306840d781a2a06f0c0407b8120a06b153c0f750338aee016c1f0503183da40be037902d8e5e1bfe40986fea0571774303502983aa0c4414b81f0a04f09040f650258d3618ea14cc1d5006e0a640f850238162063c0c981c2a0431e143f3c8050fcd407e188901d8d3a18ea37bc6f70ffe18ea80dc0f9024140662ac831503e1405e1e3861301f2122280ac12120271ccc388c7ef0e21404609e8655201f0544337900d8e361f2c406500b8bba0ada804c3bf0276195c1a1866f0ec6208440350078d021362802c5610409400e04380b09fff0f347ff50018afe093c1a580610449182e7fd81328c0b1814363860a9fff16ec049840e9ffb3afc1258df48de71a2c1cd46f18bee1524149869d058e1d443a986f10de61f943ed85c90a37146c2cb4ffb81fe03f40e14ff983ba0c8412582029fef157c6e64ff38eae20443fc47399fe61ce222ec5e708b93ece28585e708c11ade0c78193014e070c07e8fb28d6b1ad436186b69f67077c0598029031e064c7d947918a1611723c6c7410ebb1efc3c846ed8dda1e32003c007000a0bec3ae4ff58f1a3fce40887d68e8720443a14e3d8b5e16b471e47a38dee1e8a7f8c57107bd3fbe2cc87d98de21f623aec3850c2a0b323acc6f70eb91cee39d88130eb13fb62b085671ec93fae39d88130e893fa6370866a9fcf204439c4fe58eb61d1e40287469fc707741054fe18ae61662385c7c70fea1c2a7efc143028200a27eec68102ca13627edc06504493f663b5882110293f5e18c810105cd3f5613482b486c33f544f0836112d93f561b2836f12a93f4e7e9837106ca23ba7e9c9e106c623fa7e8c28f051a09f462f4fcf852a0a0471c4fcd8bfa17e477b4fcb886a303a7e4c1b1036e067a7e3c16102ca10427e2cfc51dc210e47624fc5884e10847674fc388723bfa7e0c1b30372067a7ddcfbb191610dc7964fbb887210d46434fb7868a0dea0f6c1d503d90bbe1778fb71f76366c1788e7a9f731b0c136839e85df3ee418382ef060635ea7dfc6c31f7b058c1ce4fbb85ea0c2c6b74fb79f6e3ee67dc82fb062235b27dccd8b05ee39aa7dbcd7d1cbe0bfc7604fb58bf217f47984fb380c2070a7d8c24b0551) (ReplayFast.packedGroup 6 0x3f7c01482d106b140e604381e12071468604380b8934b46844d289a2a34b0fe412d519786d6465a8d1c36b0276195c1a151a1934a171c512519f8b861aa2467c4e3119d467633b906ca33707340a851998caa19aa4c5c13b027a262a8cbc13b231d46560af81989e9332ac4098f4908723e22083c10b020e070a49ac4ed09de138449a519389da13bc4675191825e06628c7c6e3222b073488a518d8026006c05c518b82c6070a8c4c163073d461e3618606a30b179c06a845ea2cf04fc8b3518385da45bc17750f58cf643d28c0c163213944fe0b1913ea2ff034410e82b6a2fb015410851698bce45a28bdc2b122f306f41ae517787da11828bac1510e361d9a390c721031124de27684f3126d45ce22791718f361f1a8b7c10105c51a9682486a48fdb1da43f6506d8dbe41b28b6d0bf056d45ae1e783cd09ad45a606a82b6a2cf19641a0516588ba150c8455163803a04ca8afd15f02a11e7e392879ea2c31b14363915c8e431c843b8472382ae19e4391818aa2bf1c6438f40b1808202c21c6c4f1071914963ec8524a2b7084c15982b10da2456a8aec213056e456e0de835a8e931c4c3a4508b81aa422a8acc7d90f05455e106858904b11a2e345826f073d455682490c0a2a706e4078515183a2447a16dc26d05b5453e3d687c48f6b1ed43e1510da21a0f4a8a6c6e72055452e2c483faa293011c10451478d9a43ba8a2c7a90f8214528a1c21d05b70b6c014514183a202b4075513f84ce425a09cc0c901d504de09c813705961d6437a512182ae44820b0c15f02c200a2890c3ab2241435e0af81270339054e28a90d702a544f636286cb0d6544ee37385a50c0544e6343839d226f189436b5135808e3f8a899c7d90e5d44c6345839ea25f071c89490ff875643fa896c6e722571694866512989e21b7c289512784ce1b0c363839f037243ba892c6cd073d448e0ab91218cf20e3a88fc0c901e14476109911b86b606f480551198fa21eb425f51178f92143288ac51521ae0542889c2b1056e178413c511182ae062c33e87c30a1d443e0f7910d8e6e1e2a885c67b07fe132a884c26b0b79441e7ef835aa20b1a3426e51038156029401451018cb204fc25f50ff82ae13c40e487c30cfa026c0c550e78ba2439a87ec041016543ee343816705c20e8287cc0c921df099c15a481d8b821b7427981590cee0ffc35390ef09951c8e3538723103943de2d28604a1eb057426550f38dbe13b42e3906da0da144a878c16509b543be3be881aa1db05bc34684daa1d7032415a50e98192429a873c0bf089d439604480b8a1c7062c8268512a1c31bac3c050a98192099c853c5dd0569422e2f382b4a1071e8c3c3506d8d4e41263ff87c28e971d2c394503d808e40ee2b08208a06f0f9c1fd50358df21c9a3e9c1ad0fa540962ed845ea047155c86547f58cee1fd280fc4f1218117962f285a6a033400c0589009819a0ac27f8c47f0c0920ae2ee82b290531dcc3e64827821a18a4174482583c6429a35bc0410d6d208e02090228b03077c2c045118dc61442410c5512049207e2ac901e90330dac8044817a07a40ea409c42721052046019908a834719fc0d1480ba16242a2402c5b320d91fd628190488f970f0c7f847bf807640623ddc1d520691dfe01e903683d307540f4426183b20982132c1d904c9098e0ec82628a27140428943e187860f821a1c3bf068508460eb8210841f075c107433f877e0cfa19ec3bf067907be0ea81ee83d707540f5425f83b2097a0f8c1d503e10b360ed82cc890f0f1c24343dd87860f721efc3c307bd12161e384848997140c265444f8a0e113a392c77f0e491dce3bf87728ed31dfc3b441ad8f9606b2390c7cb0e411e763e5879c8efb1f2c3dd471b8f961c6a008c77d00211dee3be877a8eab1df43aa47378efa1cda382c77d0e091d863be87608df31efc37c47098f7e1c223d2c7bf0f491fce3fa87f28f371fd43cd47ad90161eb23ffc819102d1ed640c87b48f2f20643cb476d90321db23a6c8190e991f3e41087ce8df7208437d47b390421eca3d4c8210f511e6641087988ed720843b5476390421d8a3f7c7ef0ffd1dde3f787768ea720143a945d5902617523a8c8130ea11cae408872a8dd7204437547a190221e82360c8270d811fb641586c08fab208c36047d390521b023e8c8250d811f3e40f86c08bab1fb42ea45258fa21492395c7cf0a491ca63ea85248e4f1f4c29241ad8e5206b2392c72b03591c7e39381ac8df71c940d640118df6004237cc6f900211bd637a80108ddf1bbc00846eb8dd600421c6c1c90a02144c3e188190e3e055c0c488170cf21a943e088210ed60c041c64391877a0e421c6c3bd07190e3e1de838e8993140c26444bd8a0a12f225fc505097d1136283844c88a3141c2284489878e1222860c5010a211436280850c8a1f140428750b7849a42da803c509200d427e0f0909e84170774105507b83ba41ea839c1cf20e542062d99080a09f0f348275051879a4142830c62920c141161e690448533155414c500583ba4012823c3cd208d40ce1e19032a08314248204ff78ace3fda7eec4f91fb93fe60238ff884130774104420383ba080a102c1dd04091186285846089ab142426a4413879a104a206c3cd0819102e1e6840a9faf078c7eb445b8a16116a22cc50b08b1117e285845e844b)) (q (ReplayFast.packedGroup 6 0x4af628585730ae22aec84a8b208f3f1e7c22752bb80aa08d410752b9884a2c3295bc50b0ae615c495acab7212a2c2a595c50b158e425459551918a124642959c10105d14ac659884ad08422c52957c50b2102165c06b85e909014ab628585730ae24aae5609095164d4a6e54584251509499e261925296a7156c9334b498a12142c8284b3d80b615dc1ef4b1b8c26240c80d4a7194e22c6c94d8b529667155c8644a71967a2ccc538843316a52cce284850b20a22ccc20b84a516911e8e3d186f4a247073437190c1143b42d433747bd8a12406c3dbc63b0ee705cc25d40598c2a1c542ab83c106021dfc07b863b0c7207140ac8619059a0b2c27584c9075604ec3db87bd0eca1dcc39291a300b2448a50cc4ff0a12142c50e8a19027e46d4061871f8f5a1c7a954c37320211bde37b8786a54f155c85652a58a12142c04985bb08254a8e31182e889771a4427e444b809e1baa224c4bb0972112c22487d2a5374a6c20f8b328187030406186eaa187159410549098a124242482c11f1207430c31d48cb9196242448184f11209242627284eb12114a8684884b6a53f0d6c172529d808e48a259ec3f316794a6e284850b20a229c421c8b52a52f19c485a850ca52b47fc03a519182061242534c7ef0fb90c9e538854d14c24a54193919114aa00f41e987810f161e0c7f387150e6e1f645349297253a29d42538a6f0302048417c830514b629741bd8fb725354a7653083130cce07bc52e8a5707020dec125929b866a29649388a30a52f142407980f901ee29b452d8629092146461938a7114c215340da81bb095212bc24c8a6f033e29d4536869f0c2646441e987870fde18ec18882fb14ae296c90bc101210946460198a30864f29c4530854d0d9e06fc0da81bb0da6485c01f803d14ae295494b8327063a297453a839d06b2199c405919103e614d290bc2ed14e24a54530854d242e29741e9878b0f061c5439b87d903de29a452b866714ea0c9c18f8a5514b603dc0908181094e29ba90bc2ed252a29842a69297242e295a94cc78907a54a5e176832106460c5c52a8a7514b600f492fc61501ee0f4c3c0878b0f0e1d5c38a925ea52b091c5185091879e41827f0c7830fb21e2c382857100ae165c15f806e94d31534285909114d242547f08a58a5271b7c35452918d1a05bc1cf528f875623ca30cc6190cf20b32946c47908bd233e85a866a9197232c46788cca0e341c4166528b848e4822944c05b041d4a169428120a50f405414c528589121e8438647a58f4a1d7a900d20109094a0e34084d4a5030fcc302527f8b76104293ec16509b949ee3f68342a4f315cc02a820ea4ef15c402b83dea4eb0c4c80e817d10021c4c80d5273868a0892938c57322f949be2b88598a4db0d1417350358b5a40d2935c6470d5d49a60488093073d499e01f81f0a4cb09b40b58398a4c7083c16387530e79498601180b8a4bf1fbc92ec2cd0efe496e1d5863aa4b31a4c34b87cf100e19ba92bc023016949562ac861503de0b2c3ab872ca4a703ec30d8488a4a30034166524f8fde1fa28f1c61b23c5493616687610e51492e3ab877480b3075c03e80590021492607b803d023e41c41655247a0be01c2922c6eb0e19490e7f3820ea4830534856523f803602d291ec017004602ca80ec613203948ee3338638a47315c402b859700de11bc1ef52358ae248d291bc06f2132165a91ac5fd0b2d3f961c28fe4a4671f5c2cb51c78ae2165a816d02d238d48c61fc80f0a45f417c1e9522d807e44340f6508180660f4c82f806e8f1f00fc90b474b8dee1e3a2d9c5b30e96420290ec703243948ae1b58988a45315941938fe2a44f04041755225827a4664806814ea44717a42cb51d7a3ae252a90cc03f243207ba910c05700e1487e33389c2a37b00ec0a6823d2379487606d806ea43714e4326470781b61bac38380a0a4331cbc3ec9090a42f44340f7521580ae0534038520b807a0f4c9058782a42714c42b59047088a0f7a908c7d90b2d483e22287caa41b15c4397920b8fb248262fb8596a40f00c417f87baa40b16bc3955203849641aa900c7a30f1d47fe81681eca02703dc17e9012a3fb00ec184814d202547ee00d80b2a3f3114c7ff51f7899a41128fac5710e5547ce3b3871b029d47c6086862905d547be3f385c89fcb000c00282651fca0b328f6ca1323d70dac4ef51e9823e430c31c51e78c460b928f2c47b208d42261c285af2111478e1c282cca027047c80987baa3c315c48efc05707c1477601d811f202607ba848c5712121476e30d80fb090d476630a8638a3af25341b388e6a3ab1594104502588fa40928e9c3bd0cf21f3a8e8c1e103be0aca89bc627226d473e4538473137d473633c86a6a397344477683151b05472616c810f0c420cba7eac029217e3f528e3c03b03d1471631f86452119470e15a82b704d6085c2a251c18d8a1b4430151bf8caa04f425f46a589c619dc36f81c922520ec43525173839e02fc8b98514a37b01c481681ee818b03140638028a37719741ae51b989c20ffc2328f7ca36f196409f8342a36b04f432a84bca367366411c8bf4a3631cdc39451af859218b419851ad983e08e46e651ab8ab60f4a391c3ab0e4546a68d482470472361a8d4cbe104762e3235fc7c50f8e20243f9866f0d7e17fa3e6c51523461da63b487cca34f) (ReplayFast.packedGroup 6 0x29a418a8a42898b00c42a7928b051e1f8439b90268923142c5944069a5964b4c0608b25078e00c42a784ab023620443c58737067e0c3c034415b8956046a060c0c1092e2caa060c509079e418438f815b25a6090490387330fde0bfc01880c124aa1cbc3ec872d0eae18542a78a2f00a613fc31c863b2026199433091a30c321d943e885ef0b2d056e24c8a688237142c95a40c181f203dc0608b250c521c7a08ac34506f1002e120854f061247f400591bc8183142407980f909222c9203fd2230901014e2b9857125a603042b885730b121314595805314464b04188806995d62bda029c5710ae6131459587af256e00cc0608a2f0ade145c28e84ff0a120c041e987810f161e1c3d087150e0a1fbc38f8909164a01a407c8487023612240b9815900a6163c319869109d613f495640698ae615c42628b2b01820c0438f8909164a1ebc95b80330a2e0f4c3c087a10a3a0454244814b0ae215cc3d792b7098a2cac0608313022a01fc517814709fe15bc28e80330a2e0f4c3c087a106021c7c4848b25090e12fc3d887250f5a1e0c3ec856d0a3e14840ad84c70dd61f440348665258e17cc2cd471f8a1645ba03fc0330a2e0f4c3c0851f0a420144375807d00fe4af49528ac8898b15c42b987af256e00cc517856f0a2e147428f852109fe142c2578a79094e125c1e992ad164a1e0407c87a1090e122426184c5257a4a9438f814b028e12fc3d8872500a21bac03e8aae8e3f15cc2b88497164a129c956851d095e29e407c87af256e00cc28b83d30f021e8424484c5090e1e2c3828715145e15bc27f811b09ca014c2c7890680a701d403881c700a6014438f84be8f5f2ae41f585710ae61ebc2558b2a8f5f03042b8831315ed03062b8857301824adc96987af157312b453447af805e1eba521c0f9090e047c24486390c7604f4332867722311ebe2b8857301824adc24a8b250ae615c406092b707d62bdc3d78b2b0a2e28dc25292ac946f060434f8b1a8f5f030425592b68ecf092c83f433f848207ba060d2db007a15c42b98a3706be28bc2b785170a3a147c290856b09fe142c19f8b2b07a61e043c587a10e2a1ebc84a906f009e4b4c3b38ab112120c6c59280f90912121c85681210dd6056409e84bf0296290c060871e8f5f4b6c01e8517146e15c42b9833f16560f4c3c587370f021d5c1af856f0a3a15ac55c904325a61d9c56d862306360b9c4e1801d0b1e08940f7824b25811d9e01e83d30f021e843ab80f7215a0b2c0a383430ece125c3d78b25097e121a821c335068a2b6c07b82ca867f4b6c01e910f258215c42b98a370ade15b428b851d0ad6432c332858f067e2ae483783ed2086013c969894b81c6420219fc03d07a61e1c3f7863b21960d7c51784ff0a16425412592dd0fa21d9496f8adb067e0c5c1a2894aa5bf00f41e987810eae03dc16591a321594b7628590950d2a2bda517c50b145e4254516510f8a2e147488752db8ae215cc28b851d0b12288c53492c1095e00fc595910fa1960f4c2c7910ea2df2b6c84a8ab0946f15cc2b88a8b146e2424969916f005e2c9407c92da964b142c55f9095164945be8b78a689487142c4e384a709ca4ab251bc5730ae22a2c8b78a79146e4b740178a42a5bb45bc53c85710ae62a2c51b8adb01ee4b4c96dc14d0ae215cc28b851d2482047c95b87130956200491d8b2a946f15cc28b850b212a2ac451b83eb01ee053485692b6a5a7142c5219095146d45be2578589022248a496085730ae22a2c28b851d1656199c25692b7007e432a575c50b212a2ad2545c50b15d6425455943278482481a024d2cf14d20c641a2916f02024a6c36781b503760e7c9698a8b064e299c0cf8048a5b3083c96bcfe70df94b561888ab4a5a7021c02083190202078c1a28fd70a7e00a410a8376a583142c96052d183b209fc40252cf8daa070415b47938e0a1e4a966c28b15e94b2e2578a68a59308ec5384a6994d22a328c8c34505c929a694d8a550a12142c5348419150e0fcc20f8a80950b14242858089082529a68288a84944748a45469229144629a45404a23894a288a534d2290a1646442849051083e2a122cac63914d21652914c4a91445481635784fca323288c94d84a914a92a2e19384b314cd28a60ec85492409288e36786c90d662a2c51184af14522d545a686a1161128a6514869b0d3e2c1a514cb4b0d3a2c02511ca8b253629c436a86c90c0628a45119191169617dc50a4a238daa07042848a230bee29cc14f82b4a32309ec28492cd0bee29cc963829f16922c1c5678b35259207641e283cf20c2128c8c88ae3163a18341c2854d0b6528a636a86c90c06011c5389229259628a42fb8b5515e2199c50b4a299452142451192cd89c22892514cb4b169a2bbc2fb866714514b2e36a81c11ff20ada964cb3509862d12545ca8b151a4a6c52a85090a1641442118a8494d70fcc535529ba5924a6a565c0d709012abe5659095155d4b2695286d503820ad2963c50b0ae615c459452c5804604ca961c10102654ac601b854f051a08ec0f6525b8746496a94dd29b09524ac22c6c58d0e554aee2b992baa04f153c8134b299652425456252c18ae615c495fca91212a2a72958ca852562108454052b187e6106c543529ba5624a6a95cc483096d29e628585730ae229e484a8a82a56312b495884372571))) (q (q (ReplayFast.packedGroup 6 0x15249454ac18aa64832271c4e323392afe2369172957b0c248de4abb8dba467a1c6c3a507190cfe2a7833e8a3f00ec28f4ab98a9a435255bc28721112ace0ae910a8a2314042884a438dc62062144c2891485241e0a18906956300c48134aaf846a49c2555c5db25192a460e4912890230f04408480583b220123dfc1d50f7d2a2e0889228950b032c8124a798a123f72024c049158529b602290e494bb17dc4a24a59a35208dc1228b98948701e42d782629477133420845798af215ec36b4a378cae0d02518c2530ac20962517c267252128b6043808305692866289917108a1281e011801701d2065405949f582ca13624a7c6d10d9a18ac2eb49138b6a104a02fc05f0385241e10c835a8f7b090c8d447b183a2031c0e147af81ee0452380c573041d185e30b8435083e3c5a30bcf0308463bfa272c61709ca24ac23589248c2f27d42358a068b37177c2a24599817e11bc2e884508a43024426884108a2f021c13c44ff89c241ca263c1c903151316371919889732cdc9528ad087c3185416543278dc607348a291b48337188c936411b8c46193208ac03b202a07ba02cc05909562c7402c84ab022a2a6c02984c51481045625585891446045402c8497009201a458980f9148200bc08d8ae9029a48543808711023e0c1457a411b94460c8c1bc824b0086299c08881b503762bd40cc817d121a0be41be834515b1045602c84ab048e290202cc54d00b2148408a811b047e066c54c8a57253600d40be80f9060a434a0cdc2490a9a1624511803d01f2066a08dc1150a4201642a68589064e288c01e80f90236066e1e9878b0e2a28fc0cd8a30864f045429080592596153401e80f907a61e2c38a87370a3e2a6452b819b860a0f8208dc03300d215349179214822b14840cd84af14d203e408d822700b20124193831b02290c9e01e854d07a61e2c38a822704760c9c1918380864f295c54c851707c1066e193811b823600fc02c854d07a61e2c39b819b256228c20cdc11b007e153403483d30f161cdc02987830fb2165c0f68057057e420208dc05900d2153402485890236295c52e8a230646092c01e8a3107a61e043c587830dda1c143ec819a823701a425c811b14750f860be81208237014c2a6929b006a0f4c3c187d90b32165c370878b0e0a1e04376862d00ae49dc91c83e1210217448cc80bf094e203408d879d084a113a25cc06900a6153494d803507a61e0c3ec85990b2e1b843c587050f021e84376852101f218b427f859b145628d402b927724420f8484085d1028e052c25c9199017e201c40787250f9e131c30b84888b3701a42a6929b006a0f4c3c187d90f161c143c086ed00b20124191824b0336129c21b8a4a8337014c2cc85970dc2044431681b50376015c910923907c2052c8cc880d094e1f240cd85151226045c4a7452180b201a42a684970c5a014c536929b006a0f4c3c0878b0f061bb438287d90a42166c2cc85970dc2292402b922107c246d438fd1990bdf1ea4403459b892e091c5244521a53600d4034854d07a61e2c382852104922922290c035242a292228fc30903dd01660348059259600f424b8a490a9a0f4c3c187d90f161c143c086ed00a6015c1239239255e2ce202cd2cb0a3e0164290823b15551486034854d007a0f4c3c58737155607b47f08a4c8a3f0164034854d009216245118565007a03e41e987810f161d5c38a87050a3e0bb418f81210a4241545718b0723c62b3a290c06900921624511803d0a9a0f4c3c5870500860de411384a702360604583451f80860de42b28209044e293490a8af086f31594191851e80b3012402c83790aca0c8c021851f849608221bcc059095e29a407c84af14d200f42a683d30f061f643c5871506f2145c09084a70a4208ec28f452180a648221bcc54d0092014c1a2831b06f2089c904451f954a060454c45178a2e2a541878ad68a2f0bf417c8a9880b301641228327848e28ea02cc54d00a612bc9058a688093162402c8a69253629645118a9109322afc2a781d500d20f0c0298521158e184c28b84ad156e0c9c1e9878109521e843958ac10b522a1455d804924ce2ac228bc521158e162402c8a6914462a4428b854f0a3e01a2290c0592595147e559823f0cce48642568ab68a2f12bc96a8ac680b3145c55b8589064e15341e987870fde1e2c38a8059157e147c56084a7158e14841898ab48a43184c3de451f8a2e2adc284850b083a2aec8288ac50876296228bc3f3094a2b0455e841715762d2452c84331589016602c8495156d016603483c30b12153419383d30f0e1fbc3c587150f021d5c28483cf20c22ac40ed84830a2e28b427f8493092e2b0456383010c2a016228bc50901f203dc55f909115610c9e01e803f14462a420add2770eba1cd208dcaef14960306017921480d301a42a58b2b0a9a056a034d2d30b1201a40608a23005e046c1938b2b094a125459283eb164e2bdc248c313146d0c9e255811b8922046c1e092d310221e0c3ec8053251505ee1258177862e045202cc77f219642b431d82cb02ee05ec02c84f11431030628592be80d301a459592d30062153c2c480c1067e0c9c18a830b0e3e012454540c181822c940348b2b0c260f1c96980310482153c517805309fe1cb439a87330e5e1e8438987890fde1f6440885970b32046c2f78661095a) (ReplayFast.packedGroup 6 0x462280ac985131e0e944ce4e539e6a3afc333899a9c3308c41228de89323091c5f145fb8b1217ec4c88ddd05260a0c70c8e531ad138664c885fb1bba0a4c14a85290d9a159c12581fd03f6386480a914523fa4566641841f19014056149829522b240542158c80a2b346f40438e31816a454405c4e1985060a4c14a852922b210ac70c920d083e320c28b8e30a2b338bc28b8c80988b31146cf84271885311621c841f188941be215843318853ff66c68439083e10ac6208d912386364a6eec5f7133126462fd8589132237742b28d9904fe35ac729c2ad04ad37764c885fb0b1214a436686c70d5e394c6cc90890ad209fc6b585171bba095a729c22706be14a42b3824b03fa07ec7298ffd228a47f482c82912216315c64d8b71057e2aa282cd1a91e0d3ff60fd8567044e1b347fe910b0bfa0afc7ab8c131552384a7fec1fd0ace089c7838ffd17ea3c8c21691e31915394e0fd824b0ace089c1af85291ca60a4413f910b057e416428b8c5719362aa45b850599bae391c5548bbe9ca7159c11385471e0e3ff45fa857322b241ba70cce530a2e40524c8c5fb0b12264470c864b2322416412b520b810e02d28c8c64b1322162412b8d990a560ab46b591911af335e41c2898ea40f468c32b90278ec6409a70cce190bf53f5e92281209c3326442c483d50ad137763668045055a46f24c8c2270a521b342b38565049607f40fd8991133217f46ee8e19241645148fe8fd7180230242108b709faf07f40fd85670aca092c4c889990bfa377470c86cd044e482c8fe8529228a14ac4c292071ed2326c7a682fb062600b406d807b1d1234d47eb8101066a2abc842874102e61c24050520780aa14ac90a82fb0626481c2108c6d18763f5c19a9229955e1d04911c7891021481e1138547240e32ba90cc1af037203aa90acf691f1e108466451fd8a561b3436a91bd010e02e405a82af02c603a48fe520b8a8e304c7ab805523c632e4903c0db2101478e8f191bc9c3314ac4c28e19241a481c90a920b243210847b482fb06263a249598d34a433332417d831318da4acc61d521598460bec1898bd325662e12906c52908aa150c804840ea41714ac29485172386481c9058e5d05f60c4c71192b319e1482e9688feb2575481e7c782fb06263a5c9598d449c333e8417d83131d424acc6a64ddd8d9a14ac29486d51c26387c6ff8ddd228a3834210841d18ae38648de808701720abc0b1819523fb0e748c58347020a0b9a8dec39f231205ac05c4ddd930a0bec1898ddd256633724c8c1fd0ace089c1af85471e0e3ff45fa80551322252c79149918a52264471c91bd228a3c6c2108c8b23c7021c05a80d7155146f628b85432353322c8a1c4211e3526468378aa90e7a035c06d87471916201405a80891e3517ee4c885fb0bee37bc118899905260a0c6ae82ad1ad1416629586cd055a41626f7c5290d9a1b1c6f789450d5e422414982830ac636346b4841f0856145c6c891451b2517ee4c89143132236642a386cd0d8e24fc13f8d6b055a359c2b985fb0d5e158c6d38b9b257645665548fe7057e48ca554c033154f015495d92d700dd17ee4c890890a52366413f8d6b0a2e17ec366906102c625bc1ce83af063625322fdc9911b3209fc6b585292112021c157851715522a9c1af85890d9a1b542e585691ba2011405c80b502c607444b5839d231617ec164834712de25544b286950cb21fb48b351458d9a1154934840ea0b30e7c7ee816724d937b60e881989323159c4c885fd228a37b4294842b0866106464091a91dfd37be52f8944932345142fb89911bdb0a4c4cc4991a28a17dc36686c70aca1abc4c8828314be08c41238ba1055a2eda52fc5c7130126462fb85670a5225144d48231048e26446f58def083e10e46f691c3189d264682c910f1faa26441de86790ace2f9c2b285290a8e172c20f8439237a478c34b91fd1856297c8ac8c62a3fb470c5f551e3991a3c748e1c455208d46f62948c851e2a46a62f39046a28b1b3436385650d5e14a48c39145052209fc8cf82bd0462091c8858317225246a462b85171bad46a613f82ad177d467e8b786cd20c2058c4b7839d075e0c5c4a6516f92de0ea44ab5145a0b2159c2a38f071a4e00f41e987811fce45bc2b38f0720b2349c01e85470aca3cd41e987870fde1e043ab8b051606172c106910f1faa39e430a830101ee45128c3d1871331467601e86152045461e49f8593133545ce09e9114a2df41bc6fa51598602185401e90230cc21fb496f5145a0460b34165863b0cca195c96f86790fd9450e1238b9aa2531b341ce8163142a0ecc49551198c2a03dc166510f8a561b341568fdd073e0d1418b810905cd442e50a83af1381439615688051ad5432e3c08fe725754226844829305223132844cc41052a3662837d2bb17e941864b783b31221416602383210405410e0e880ea87c303dc1f05027900e19aa812c05524861e0280ed1591585405680a8293052232e280acc85052a3c8a809c6cd24d20e740b785e712253f7636682ad07353f562958527068a49cc00e82ea9ca73f54149827f1ca53f5679182831c651ade0ef86b6965700dc9434b298a9a49022d9c3c50b652c9e8e88fd4964b42348e14153839a054a578c6cd230d2bbe0f1914295d714fc82c4adb8a9648ea567c31320392b162a892749587)) (q (ReplayFast.packedGroup 6 0x14a436686d51c720ab428b8df52316058c114839d020a209402780631e222fd42bb803123c5445e0fe893f047608dc88b8999132e179c4c9846b0dca1b3436386af0d6618b426f92971335445e0fe893f133208ec4cb899d0bce264c23586e50b96170427685ff222e1fda95ac7b315654ace01d81eca55f1b547ef918b0386444c0af821d005149ae36686c724d54126145828f051a322a55dc4f11522412455d418d89e22a44826818c96a338745a88998871b1b7c1c6505ba12a416c15852ad94264a6e15f88b892173f9c38048f191e2270c4d9836b11d523c6485837106ca23c2485c9e706c6242a946cfcd1dd617dc774528b92c611ac4b4497192e211944bc528792d649d61b988fc9bcf379c5f08231173d379e123822f1bcd2e26121822d171149564b682bd142530fe61f9254a4e3016c38050bb811202d2626cda7189a10846dc4e1d9c3a42ec15f888ea0df41bc6d3842d189949a66e08295188d27e6506846513f136d66da8db91b4e10746e44b99971208c45cc519180c2464292acd6b05023132922c0b51ffb03347fe52418ae64aec39cc7390b2d30fe14a8283187d230691d88bf917e1194460523b93f211b450648cf8c5e233c28a5239941a27e450981cf017e11b4371845122e2145290fc1cd0cae04ec371921e9c3b387485d8892a43f14543e287190eca202490f5233805e2a9a90fca37029e0c04335520d8dfa01ba8dec5f71ead352e8de8d4aa3fb15dc8f1d2d900dd46f62fe85f91aa9352e6a685f71a9546a632b813b0fa5467e37181cd0a29404e809899aa0673fac107475d8e821d748195191869608926d5d1910bf236aa8c8cdcd0bfa37025c9c41f172536ae2fb8dbe9b3b367420f8daaa2df015c840512987e603c2885c02f172142661b9893ea0270d944c44ffd810e0ac270cc1171bdf436428a4db78ae6165a6aec10105cd312e0de80ea9763426403746c18bce1202331c47b01e117ee27383ff1f11158e1238bb083fb1b3436385fb0cc607f42b182930506312c6cb8d7d1ad2157435782ad0d8228c414982831ad20ab46ae822d1bdd312e14182930d8e1b342b285610d5e3ccc75e8e37055a37cc11686c112d607ec72946c1946238622b1c5fb0cc6158c4cc86c70d9a1b0436381fd0d9a361c2e0899d0d5e191c610c99b14bf26141b888e08d83157435786c08ac71b1c366856514bd07f60fe855d0aca365c149899903fa15742b285631b4a14a46108439189530862fc8dbf2386107c6db41fd8d9a1b1c3578c2103f93fde32b866e9b6b36d46d184231b3d36d620f84351b693086149899905261b020fec1fd1842365a70ec2bb12d538662e182bd12dd30862af85291ff92d4644c82c1127d07f636686c70d5e159c2b08b5103fa07ec70c829505260a0c6448f051c6e30842158f209c331b343638a5f8d5e297a6bcd0b50a29308629491fd0a2d2d462b085670a52297c14a8293050632247828e3720f6145c18b9013083e3c625a7ce1d045e308252fc9990d8317044ce46638bf6297c70c8d790cc637342d185fb14be38646bc86631b12374436386cd0d5e1b0413f8d6b055a359c2f3822d1fee25aa360cd89127e090c5cd46638ac23ebc77b83070cc607ec4c2827f22de396a331cef70d8e3ebc5a78b510d9a1abc2e5910b04fe396c1568e1b0bce08b44b1896f12da25ac34c86950cc61b04233910ea2173bdc872c99b127e0dcc4704e198aba15946e64d798bf6297c6bc8e190b463732852c0c90561386636686c70d5e14a42b081fd03f63ebc70c829104fe442c6628e5b057e145c15790e5138a22ec1d690a5125d43961d983af123642944534e1983f63862852c1d123fa03c270cc99d130a18bc4cd4d798d9a1b1c35785fb14be35e413f8e191ba235ac1568d670bce3fdc852896a9fef09fc6b582bd20c23ffc4b789631b721a7c1ff8dc909ee259a70cc27f052214a42b0919f198a396c15e851720f60c5c8944d798bf6297c70c8ff71b4e297c6bc90e51acd461e3e3910f8fe617fa872c93f214b08bc5cd4d79855a35ac29485470d9a2e6c01985e707a61e043a190e51b7235e49489269082535e67ea8d789c33158449f8e191c4f386c1178c1e9c331584156910f1cb63f544c783851d5d297e79885611b3117ee2c485fb1c3217dc6ee82930506297c2b28d7d1ad2091415682551bdd297e70c85fb1bba0a0c14985f70b121b3436386af14be366c6be8d690cce0914852897e94bf17dc52f81fb1c4e451650989c106e223f2713ca5f05060a4c8b78e269ca72854509862f1381297e2fb8a5f048a25aa52fc283052617dc71382ad1bc208c452f4e198bf616247298e190ac615946d38d991b1209fc1228d6b055a359c12a896b057e2aa45cd4e199ca617ec2c48e191b3236246e8827f048a199c6b5896d214b0ab412a4e19a14a09fc70c81fb228a45be1568a30a28b38b472e8307243d3866852827f228a25ac1228e19055a38b28a2c5670d8e1b3435782bf057a45bc830896f12da058c8c483af055a0e744a682cf21624642852c6d10a5a14ac3668f351d7e199c122896d03fa07ec4e182f5061a39e4693810125660b9c48390a49ca717ec2c48e531b12091412d893e9ca715948c381fb1ca628c436386cd0d5e405436686c70d5e26144ce83b1228a24628c8cde91d9e2aa45f15145855a) (q (ReplayFast.packedGroup 6 0x23f40c2c5dd138222dc0e686e30bba179c157923b25fa06143e2892b101228048cc86731ca50f66371860d057e220441888b1114e20d40e6846b25fa1f143e087ad10121e644598655027a0c9c35c84bf2332463c6f780f90dfa0f641ed8631005e1e84061872b0dd61224203844e908707f499a933722ce4234431931d14be210c1b5885c94bf4cd499b8a5f263b07f499b916710e2423252fc86303fa459c84680d7044e17742f38a5f10d94b8632486ae94bf1b8c430884310ba11ac0e692fd0cae04ec7e28a5f25c1218e0fe933722ce423400c80c90da2084c438886306ae094c98e8fe290c7084c00c85dd0bce07f41af83751fc6218c2c4825690c721b437188611086218c23581cd143b4bf432a8a1ca66f177415781fd2672423415785dd266d4ce643582bf10654cde43682bf106d4cd62ee82af03fa4cc48b3908d266721b415e8850a66317745a8517b83c2077c0f1917a9ac72ea411c8d62a65f077c0ee8252a65b169412d524ba4960ee2358c6cd0d8e1ac2995d05301dd4ca60de80f0a2af073497e90b522ad42662419098a64f04fc3ae51578dc6455a992c3ed0c09424e36d81c921254c5e2c492ec8ce71b3436384fb262d044e0e685010cae04ec1df86e1212613c486087c50f821c643b291d30f9e053c51b91a30ce6044c01782cd00aa01bc381875ea6470104099532182c64c7e167839ca1b3077c0f183568cdb42d43365093876213c43179093218106260e681170312069c86c52db806240bc558459b8bc6166a157c2af0bba266293cc2d7073949c61d889189c33122c4fa444d86ea113209fc809027e18b48cc444d842611321b1c13b039a0d8c70c5233891618aa157c2af132d48ae109835d214a0b7428b521f8192084c12b825906ea082c7f180eb002a06c488982dd06b94266316862a855f0abc47046a98c8216c636686c70d5d14be96e87c30ffe1b942e084ed0a5e199c354444d85a60d5a157c5e7055e11ac4c942af9336073496e87c510120abc4c58fdd2132089c2f385cb089a035c2d8444d839a4b743e288090eca1eb43e086e51fba37bc2808989089a0efc9708657243e3fdc51b8327233212fc3e7859124e203dc309873f0fde1d6430c863a9fbb48ac4cd444d933626241b5844c94bf37bc02a87c5005e2024037866f12161bf2416d2e10e9f48cc7fb45b18dca0b0c4c492db0e9e1c6c7fb8fe724f1166616b8fdc889b073437285011336264c4c486571f8a11ac1df813b25ba4b846f787c50f82075c3ae8055005e20243cc87cf0b3211340378ff70cd618442d8882d0dfa16442c5872a855f426410981fd0da24c7c8ad835703c20abc52f931d85a60b3c84680252225297e4cd8a5f26394c7e84c821306be0dd498ed0990bce07f44cd899308d6073496e87c5101226143728995027a0c9c32a91991bde120c337862d0c5e044408b8589133a246412b84fb1fc6012c25b531b83c60f3c3148544a2af4b848ab8ff6a633064405c44bd85a60d6209fc659027e1b3436887ad0eca12f284cc5dd2132266298bc63f0d614c560e692fd25e61f1284cc8e10bce24fc4cb8993039a1b94235899525ba1f14404899b2132164c987531387da03c2988c2dd0739459e0f081df21491ae60e692fd0f8a1eb438c8655027a12fc8c7814f07b600bc03744bd897a459c2418671859218aa336c6710d7219b2987c6550cdd29663de8a58a61b1b7c276850ca1271f143e188090ffe19ac35d9092a617073409d90d8a613074405c5307847608a45d753058dbe445208ac0f902294c0e23f85a10c09455627681cd22a93596123822f047235927e8c5670aca3da261fcfd1187d4c0629291c6a5ff13e4878418586e21b8c0c252fd8dc6145297dc8152399436686c850e83fb17740fe52f989261372949c23919a945568aa9292a5ef13bc04d8cb4a5eb3ff488952f382761c644048151048e3fda919d2331bdd06161d681cd0a2a1f0c33e81171bde054c0d380db03094bc623b846b11351e4e02b91e10f2601ba8dbccb70cce32ea3aec75d25111c6e09d86e1232e466c2fe871b101a3fda3f6c3bf0cb21fb48db52ef88d64bb60e6852e84ab084c1ba8254a5d7369411c8bfe9b7f36fc123823b17294ba609d8a36a5cf01bc377c6ff0ddd36fe6df823918214b9650988fd141a4b8e37192e1839a1f3296ec6e50a294b6e4cb88e1039a23844cb89891326266c372846b0f994b6602b92d79762471a96acffb02894b4e1c981c2904b195c1b5866e8a5f1b948c3851483fb14bc0fe882503ca168c12b825b04260dec968c3d50c9615a294ac0312529403e32b813b201d3f16235919698ef3f1463f8c73083e31da77ac6a10d3a3bd2603cc1f180e109c5b752cb883e2d7c8238bda9fd74a247f58804a58f00c45588057205d4b06381806ea57f11a44d052bd9fce4a22921d2430e594ade36686c70d651c2e8f7873081cb1c2c07252898aee4a2288bcf8b198a10847b250498ea21cbc0f64825904a07f48249116954f00c4553529783a204e2412d11703fa2d4441285e704fa0a3c1458e39055a021c6fa822912d6035c2e5928b12d2244437281c917ea4a5c26f851301721f1c02287f31e0e2aa42ff52978d9a1b1c3598f2d09e225ba412cb51222e03240fe827d051e0a2c29681d1014602a495780a903a2032406b852d0a56) (ReplayFast.packedGroup 6 0x23ea0c2c01b01a2444a09fc13f02261774506413f827e459c0c2811310d247142d84185830a04fc0fe82af022607448b380c90bce1b34507886913ee2844370908d0b86119c4228a050cee139c1ff80eb0bce27dc283886903a2459c06485cb012a02a405192af13ba0efc32b87cf0f2a11020c2c2af057a044c0fe813f22ce179c36686d1141e24a4434896913ee284437083b3211a141c2e181850c8611344ee836b02760a7433c867713da20c4502429d8cae0efc36685cb0da21f3c3e888150eca1a9c51b84eb059248cc50241859252284450789bf022e18bc69384af1e6904fe15782bf116a044e2ee811311fa044c2ee8a13053a044c42185dd0da204fc22691eb0da20a74421813f089a089c089818501ae17742f389f906c50f6e310810306610d8e4ef81cd25fa1f1440486e302761f343a79196827f044c0c285dd03fa17941b1837f07b604fc07743db86c6044c2ee846307b504fe829813e87b74a1c37189df262a25aa1b1c1130bba07f42f2829d030a0d8c42143a1850635a21b1c1fd0bba0b4c15786cd0d8e0d8c82986b907420a4c145896b1736091c6e643a192d628542e391b286c7032436880eb03620d7415683419f9e316a14ec113030a210c2ee85e103fa1b4414e834108c618c4077837b0416096c1298589041a290c4ef43418bba0d04478837b22ae277a1a0c5e10da219ca14ec1130bba07f42f28381040a04fe52c896a8227044c47f8113055e061442185dd0bce07f436686c70b961b4492a89fb027e0a741a086b9210d0d0614e88430d520a7415781130da2172c0fe85e1108606142ee92550bce27ec09f89e108d60324366837b068224b40e880f101d6470c97f85c509ca28221a0c9c30dca0d8a14ec2af02261b442e581fd108606142ee92550bce27ec09f89e108d6073437286cd142e170c14e83db125a0ecc54884f10682138c3e3906d06be28243f986790bfe27c42c482d702de096415683a087b718644f883a90cf243ca1a0c5c3027607341d98a91157613c427187c50c5a41b450487650d76122c3388340853b285c157837b210e270c1d78ebe827f487c2c485c525dd044e15788430bce1b342e583db022623bc47a865708d604fc843829d0d52240214ec6e50a02170c14e88c909da186447983a923a64bea14ec5c30dca0ecc5488abb0f8e199c887413f8226179c47a846b07b6210c14e86a9055e210c0c280c907b6044c2f388f508d60a7447785e10d9a0dec09f88c903a203c407591c325fe171447c84e587fe3b8209fc6e5039204fc28a429d91de1b9448084ed0a1a04fe3e2813f11ed06262c48ff682270f6c37281850192210c2ee85e7039a044c23185fd08d627641b58ff701e220340d781d10f92430426f904109c9044e1ed82af057a061406b88430bce172c416811306be421c1b5818905264bb42c482590b3227541d486a913c50626354836b039a172c29789e2822706142f380d7055e0af41ed882d0192210c0fe85cb03121aa417681cd25fa1f1437282af019218342f086cd0b96044c149828b04fe0a7433a81d101d6028c30c8517222638b41258d6a8c330b5c7de429d876620d2089c2ed039a4bf43e1874d0f8a202437282bd0192035c30686cd0b96044c33a81d101d6025430c89e30e361f347fb85c5041a2a9c852825d053918660e692fd0f8a1d943e086e50a02170c27192ed108e0efc32b813b0e361f3451b87cf1bde4aec07b873b0c31211e4ed884589ee386233ac1cd25fa1f1440487650f821b942808921108e211449783bf0cae04ec7fb8a370f9e474c6f7858b0b2203dc33a924c8227073497e87c50dca044c41ac9e3027e280a089c1cd25fa1f0c3ff86e5057a172c2e18abb09e2138c31691cd106a044c38d48358d9a1b444ed89d51063122c16b862a8313073497e87c30cfa0dec8ab89ad1062074449083ad031120c6075820b04b6171498b4189935a24842778188905b073497e87c510121b944b1895521623f1409d882c87b70abc15e8185108617840fe86d107b6235c339d21f07f218c21edc6e5055e0af442185010bce1b342e586d1039a0f6c22682d325164bf43e0867306be0d5c25e82ad036e25941d08655064e255c8e9848312de1d76320862a8ce70abc15e85e70da2113494582d30dca19cc4b246b98c821aba339c1cd25fa1f1440486cd0da20c9c84c919887b70abc0c288430bc207f42e586d107b6487c2c4863108c617149764631819203c407781b124550f6e15782bd0bba07f42f28381040a25341b883d9055e0a4c1458d8887b33af42fb8ebe830b17741ec8a1307b2177447e818507b20f6c2ee85e7055e38744ef836b1182455a0c2c3d91086177447e85dd055e1b4470e844d13820dc40c243d9855e4a6c15782bf11020f6415782bf07b617742f38e1d116222ac235845186d6455a1ecc2af057e220415782bf057a210c2ee85e70b961b4470e844d07b20dc445343db8bba1144509845107b64cc4113835f108617744ef88b70dc617742f385cb039e48ec97292fd0f8a4c9c91c4451855e4a6c37282af057e0f6c998822706be210c2f385cb110222ac41888b1106a073409d8fc508d64bf43e68def00aa1f143e0802f0eca04fc3cc806f146e1d7422886fd01ee030a1edc5dd055e4ab4368933110861134113835f0bba179c15785cb07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c549be854f07ee29c29bec5e916862c54580937d26fe29c41fa8b3b149600c495581ed0e6a1c0c071806ea6ff2c0402985970fc21cdc5588a4aa6fb08e45254b439686142428590511662487620f8b4a9687292c5a18b4d0ab229bc11c92ab006e2c040f6921d0e692d0e5a18a6ea557142c02a805725552d0e5a5843909562c52580c28b16012b8630a861315c224245a1537b8c261222937c045016540ce8198262a487153c1208ab1226649ba4a8d24303d905b646c8915022e25420b4c16d02d1441634285450812136a4bcc16f0d1a0e72448c89108ea25e20b4c1690051419e0e890668bc70f8c2f1845e8d1305bc88246858d0a1a242a253798ab21a7c18893188a03141428089fea6ef032c22f44858aae12129bac045011202ca9b9c31122192b6e1868ada8a07065c058448587a6420c30985030a0a121228fc23f0a3d4dc637691e0a6df1cdc558536d8c360b2a9b5c01d04320b8a9b4c02d00dd4d9e02585671fc5453e96e914f097d4d963728512a6c71a742a885c8a6c3083415b52a9839601b4954527f812649fa92bc01724ad4d4e2ee900b26a60aca9afd13705c91c860ab872122414d766a88d35083a35129adc0d104494d667ff9355081d4d5e7fa91c6a6ab033415a5353819a09e2824d04905894d462bf8224a69f187c30e86d6a69b049c09690bea697049409590bea69307cc12d51eba3d6048203ac047040501ce03a800100e54d1e2ab877f0c2a240a9a2c1df0571472629f8541239200a2956d2ad1335394e0d981b9015a37b4729812b01894d0e1f8845ea5af13ec35a51dd8d9a1b0c30147f78b3a16841034123812a0a9a02cc05914e104762ad80f923b90016091800502391e76191907e8efb015c2fb8549048e4b5a0d4c3ff0ba21b742e084e70cee17fc3fb877d0f3a132c0d4844ea68324944f483ab13f94cc6488896f0756255a97fc6e50dbe2852567c551159d2b1601a8ac4a5d3156c9984d3f8dc634fa8a9c1cb22a523e637088f8a42f0c7490b44bd8cb612f2226c65b089949361b592e8867f00c419f48458d0a2112340c68125fd470e2da91c28893141c224479f8a0e1e7a654c1db249904de09d8136883732a420d842b08661064648533fa67e4d04215843318e54d0663c84391d8d4cfe7758ecf085a31fa99ec4191d894a2e2da840a88374a2c20d842d1e994a2e64d8415195d024604884d302e143262ab803d219218f24b8d28b12e14cee23f80eea30f1b948c38512a60f153c02b81eea09715842f24e139c26412c6094d658ab208aa5cccd65260e2e62886cb530ab600fc8865337a66e0dfa6e7c5571b9d230611c88c0a6730ccc99bc34506614cd6602841508563022998c5530a9a3732994c415085636e2993c54f0aaa156c7b24e0d882a38326d9cdc1083e36ca98ec03320452aa611a8aa8a05f184c30a8bcc845708ac8175261802e498298cc6130c754c5e2ef904513b540be02a81ef806240bc0f75315807a408a97ec03b16f94bee2aa81eea5df154c83249d5874e275278bcf171251381602b80551c094b8636386cd25c149a6934828f19720a3493452eda4321372972c1fb187f191c2b442af987e0aba957cfdd11c144460e491109e2f27b41d38996908707740fc80288d53210c354475d8d9a1b443ae44eb89d610a420b8efe89d73c5c20a8f02899319dc0ac84eb09914a6e13382a2a50f0ab4129526b820618aa414ca911052448292ac0c922813d26133918893f305a44fc4c5b8aee316a467c6e3119d35e63718d79098932ae91988ba827f073c09f481399563d24409843b086e3d3209fc09b027d48ee01692c081bf037c63c80db17b9084602d8210a2eb038c8ba5239825e068280fc6db203d48ce44183ab115948ae2e091cc86c70d8c890521f8c820cc28ffc3a3074a24ba75bceb51d7e107c75b51fb874a27c28f5c7150fc146ce0f9837aa32f021c1514a1b88d2286a8abc5fd0bf23eba8a9c1c511050d964e2836513c5443e0e792fca1c7342472f82fd1af943061d289ee8d471ffc351509988e222da072c0e50a251d36366874d24d6175a849c101264528763718a1ca06348f49914fd9914e22e41b888808a5f0b3c297839c915722e4440836b11553f3e8ff80709f8b17f45214fbd802647ea729c125033138667768d1106263ae269fc6db1421316e02d926298970b3c9324abb83e60aa2553cef718fa10e47664a5f925227b41d58a10946f04ec19e4a099e4617dc7904a0380ae420476749fb884234d24fcc48d09b927962e0906c93c327842fe85f71825278660885f9183d276e065845a93b327044f783a3125523e63718a0c818f031c03348f78ae22b0a47ac05711df00c481848c1806240bc0f4486386e2424a423c6550cae2792421c1c9039a232241acac1156120c60d88c4a905b007c00d801304323f7c033481585f239aa3e8ca1512560eac4f747cd9d8234241808e5e8e9f34fc6a6841f1a5d1d3632090aa8e77078c2a282df22051c6e42c88710c5e21da35cc1b126511aa647d81c512511a9e4fc847108ce27da0c6c1c9031919d632a89ae8ce716d42074671810a020c0e14663810a4c62318c18f0171186623f90f68b3306bc8a9452f836e0d62286c5b5208d1396434846510c1138e2538493129d0d8e7ec91cc853b032c331413f89de438a089c13f0226) (ReplayFast.packedGroup 6 0x57229dd3d510c211940f3884909de20dc013885f08fe057643685d10dca057443284f510e1009e064853f004e14b400c90f904ce4a6c97082b10bb2082410982e683cf20dc0e881e7015a04e20f3d3d5106e218406488550bf6079c43b853b0bba4c7c85e85c727b114ee41b81e710ee17ec42a93d510c203242968025003221b42e192f704264e5c88986cd26423f8c9ec41e7906e032434183cd0d0221942fd885527aa21840e880250a760ffc3c985dd217243a498f827910a242f4990918110b24b4c0f38a9e8f274f5441b886110aa1e4c43645fb906e17ec3cac1d108fe447a2fdc83710aa4f54430886d0bf61e4e2e283cd0d022194348885502e60ffc15e8f1b07920f347a683cb1eda035c29680250a760a4413f828b195e39346dc820b04f20bb4604838300ae00cc1db806f0e061de22fdc86d10ba21dc97b883727aa218442a85c3044e1b742e883bf0a0e035c1e483cb079a0f3c99982910752217c34488650cee17ec26f83ff08ce06a47b68f4d08821e5460487cf006619643c95333906e4f5443080250a760f341e78f1b270a09e487586cd24fa4cca9c2d3d510c20f341e79384a7b32154012853b079a0f3c9ed8d991e3609f49ec8e38a7b70f341e7828b075236e49c2885ea7b309e49c2c68926670ffc43252f7a66621522fdc3cd0bf54ad69c29382a55302540c552838da20aca8dcc17309f945ae7cc8f531567107c7be44c396da2dac2618b6694f31b842c992a88d07009429d86cd0d0609e415a4871879a0f3c941483790d220dc9ea886108d20f341e781cf22d6137c43888650d12217c53c88770dbe144c3e1867d1566026c0c54a7994f2320e37393d922992ace27b884890e34f5443083ff22d6137c41b81cf08d20f348dc88710a261f045598855013a32bc1498c8290e31b8c4384ab3a7aa21843d98ab310be099c15351b9906e073c9ea886108d229e40128019016a02cc95a93d9205545ae41b81cf27aa21842348a79004a00648dc92f7016a02cc8b58865256a4f661fc90cca56b13849ea88610db21b0c2898f490f824ad442f52f787920f3440951b9906e11a40128019079a46e4432916b109202cc97b514b825e12da53cc86d106e0afc42a93d510c2174423783c9079621a424081cf0dca4f6453c88770b8213b48a54a79a7aa21841e78a79227e219442f84e102b94f6601283c900320f34059841aa297452c8c353d7875647329eac5e707960f3406a8460a7a706dc0d8819c8bb7176c22c516b82ca45aa7d9c0d51f65401e95188270212401a3b4c1cd203e1da49264c4d9fb645a2622cc4518994f461b98900a107420c24453cf9dda370c1818f24a79b349c6cc83151e694f2e9e5831127054f2e9e58cd905f6332a9e5c2f9062635ea1b1c3ab06c54f261678380a78f11f430253c589e20724836519b82760dac8cd53c386e22532916c55b24594f065a893bf82264e5a9ddd3bb13814ef646b82c111014eee45382c112994b4e1a792d2a7730c941c053b78d8618aa95fd2bf11414ed66cf8da7276710546dc4d9f885610646cf53b1a2d219cc9d8521b8a52486a76dc41f1db54ec67ff82b2a64f09ac15152e9a64e4ba46d385491b4946f69d885fd23794ec67aa85f91ec94ebe48083a511e54eb64b68a13058222e29d5d1691ffd4ea61d889f294133ed450447018d9a0aca004c2830b5e1c040048262a74f11147ff53a5900a38fa9d1c42b08323d2a9d0c4cd09f935de4fc84fc99ab335417c8d768f4b1e94166539f88d227da900c539240120ce43582c110654e7651680b4a73728b405c5197a32e0aa20bac17501ea0482928c38524a209923c7c55b0f1d4e668459094a72f032415b5395829a239a0d4c46703510da61b489aca7271b9c86650d1a1a200129c8c47b26ed4806135908ea3c348048f0538f87f23a029c3d387087210cc74083f9270e10e4743843908664e1c74083ed1cfa2d0c5e3538d8e8a1d441634b43805a2d0a9c5c5b7099e10429c4d27f21161032046c08d08ae10329c3c3f3086610ec2528e9ca70b0bfc188831519ed4e0e9c182fd061e39ea9c1cd2905ee341a98fc213056d4b1e346931e8317055c1d5818a8f730904963479b92de0b0445d467b89620672265c91b23fe248a091c25d0245069689b82ea82bb0ffc33d815d1566132c3dc81a50f36113a9c0c1f325354dfe1098380a3d3184c07c91e8a6fb07440ce52858a324a12392c3bf02761c929b6c1b707391ed632d835b06ba0b4c1c044cb8a261ed42655177a2ee117293cc68724f104fe239813ea4571b7491552d5a5aa332464e842b19754d86218842f19354d1607d936ca5b7153c0f552d5a5aa10b421c8fa0a5ab3da42198f58a43b33143338cc89b9f4b540e14a6f885629ba5a6c5530a9a155c7d74b4b8a9a373a59dc42d08723702598c5310a52169a58ac1e126892b861688354959b1b341ce4aa58bae180a537c3d1102e10b42148cc09497292c5528b4914de10cc5a54aa596622d2c20c8a4b96760fcc58a8a4b154a0fe4511803d14e2014c2a683c107a61e049648059169a2b8490e8b31254a2b345148b4aa5931b540e09360a557076403c86ea9687036c3be4a4b968629c42a792c926fe292c2fe8b3a960311c44cf4a4b96864b24538937d1602142c2408a4b01ae4aac96d4b4396860fdc58a537d9686)) (q (ReplayFast.packedGroup 6 0x43bc9515235837e0d7c3699234956b0d7c36981bf156a083491ac35b1fa52ad690082ed247e48d4186830714fe452455a5235a40248fc1768ac7229248d4547523fa402288c1869215246b0c145845201a402485620b84a7149548069008aad060e2a62900c30b06062c22862c301218901a6124802f00e2030403451e995e647a454751498ac209348a451e9829a294a8e2d1c5007a00cc51951c5950200bc52051b18a1646c20f3c57f03cd252e117894aa36315f41f34b2f965e2c2417b8ae4a1a30a245454b35807a4342597c2ff06222b5a54ac6130c2a2a545514add8a122b748488b2e952b242454a4a7386024d1a034c05500d129ae09e85fa8a7b0fe4538441794d614f459a841d14e614f420b91af87f22c42539c3f70a7b29ac29e841d084629cc1f98b1c8a7b29c429e850b235e2c34214854d165a120406b8a45048e2aa48b78068a35f0fcc539453d8daa1b2429e8602a353015402b8068967f4a643ef453da352142c284853d08162cd61fb8b3f166946a628585090a7a102c20e84230daa1b245398b1d07ea180a8d3c013247d45ee30986151626242456c453d8d9229ac539853d167e2cd420e8b1c967f10d42118b0c94e729cc2178423165929ce59a8417167d14f6294853d0a720fd45524a6b8a12142c828917b14e610bc21d8a6a94e745ec539843107e62cfa8bdd17b163a10ec533517b886a10dc5394c07847e08f460351778dce181a226d28f1191095612a8213089a07e40fd88791bde00628b6c6e70e9a181a144c5610511457e30a85510d3a16bc31d87f90e861d5c928515584a241da883c30d029a47a2243c0f9090d273627684e71399441618a8cf4a20711dc6bc406389ee104202fc06300bd43ce0b792c6a17f058c9be50bd8fee1aca847c0d50bce45da42fc85f1b35034e0698028a0d702a46f64bb180ae038c5d8923485130944835428185024e34144508d81f2122229bc5370afe15f403380288c630214318505b862e092c7ea8208a0730c0c0f5478d8f1a4a2200cc01922d940be00c9200a03f0064882468580321a12552c019154905a600c81689fef00649a6416180320582729c0191ca53f7e00c934a9edb006488347f780321fda421c01910851d3600c874c85b7006416d482d803220b239dc0190e75166e00c859a89c70064271494f8032253a7a7c01923892c9e00c8b26818b00640624b2580322c92726c019234d37e600c90389bdf00648464aef80322bba6b7c0192205175e00c85d69963006484746b780321ada103c019040d32a600c8fde805300640144545803215125a5cfff27124a2c9aa42af855a0a941574b15884e10e46fc4aeb81ee185465443cd89ce0f32537c46314dd21a62a08868813f00fc04f4ae18bba4c7a43dc55b1695147e2a7851e90f3050457048778032062485f4871877e46a2437c36725e503960e780e490db1b7c8aa413783b604da435c3d126691fb698b93768a0b14143f645b383b216ca434c65b15d5219e120930690cb071480f485ba116416a42ad38718c921360658790908304f48af483fa33e0dac42a87c4907b169412b483388462ff2235c6490d690626433818922ce11ac432846d107a20fa0c4c833109a4744368917b10b6219c0f081df105621ac372932f03ba077c1af884110de467c3e2825710120622432c86503be0784415887a907b077c0f0882a9067077c0f0882b22ce20ca235c86510d211ac41e486990ca11dc2378878907735cc6c182f319a511ae235883a90cb03542f38b1487430e846cc48619e5e365417f8e7490bf0c046b7485da756429242cc6e31fed215632b813b0e321d94404814f249a19ac08891ae8ce7179c33945efa61e17bc8df4851832e212604490fc906f015c2bb822f24c520761419262900706cc0dc819c8feb40bc5ea861b182d1f2e7ca861b1d451e4e1d589c48e97321478f817f1a411c6e0e484ef08e6026c07246a5a77a23f2351c55707a51a0e0f982528c9b48546588f4f084e327230bc6171e363c1c20e8f2c8c734b849cb45fb839a37ba2e2c47f2299170e2a5874b0f9514fe1fc860686db0db41b989c28a77032498f452d859e0ca2272d2191bd9111e35187c2879f11ac2e89186879b0ffc3fa43cb8aae18549a28761100618e21e4c16307310e360ea85550b5a46c40f84211a5c243aa0f3c24d04490576167835706aa1b2c9b6409f8ab607b2013c557210100962bb821080431b2c3574019a7aa079c00c8861109221dc013886d0042009442f86790b82119c9e28868804b008400c81e710ee009c43693d510c221241e683cf0d1220744324021906e079c00c802510b221dc42480c907560ecc42f885521f2099c15886cd07360b3c9c08020804f006441b81e710ee212401383ab0766217c8548854804f079c41b8019109221a40e490e904ba21dc1e683cf004e20a442f86892152219442a867721e5009e9ea84e4804b00640f3887710924f54430853f0a5a0f2c1e682ed0762009438d864d1e3a111c789402583ce006442483cf079a0094344886510ee21a4176871b0d4900960f3801910be21dc42493d510d213941c6401983ce21249ea8861106e032401283c900320f341e7802710aa02e404f841b08fe21b42e28caf07fe219434192ec804f21a49ea886108ca079c42484ef106e009c42f853b229a) (ReplayFast.packedGroup 6 0x14c20b8a4b094a005c59791c514d207bc0ea854f067e01fc39687350e6e1e841e284171496129c2498b1f162645ec07c84890e52101c37c41ef802e105c525850915361534253849310222ab4551878b0f0e2a5407c87150fde18ec3b981208093012420b8a4b094a46bc2ad8b2f002e1b3c0f783f9150e1b4c036878e8da7005c20b8a4b219e2ce424e89091682295456f46cf87e2015c1fc8b2283df005c2ad823903dd14f65a484171496129402c8a45161a2a7c596853d00ff156c00b91a9048207bc06b807e8d932d2420b8a4b094a016400b86c9148a2c3454f855b0d9e29c402991a904820cfc0f7872f08ea4842367c6c91692291402c8a9f002e0fc4590805701c623041458af88d93118c20b8a4b094a016436a86c90a161b3c30483fb212a2e6412b89708d9f105c52584a500b20fc420a8a4115362c2c02b801701c64b34460407f8ab6005c285805304820cfc39787d900fd165639787d9238d14fe19a837e83af14ac2d341bf802e08e43c7406984821e3a02cc059082e124c525405980b201a457684171496142400b921500b201a45798613094a2ba42ab84a9238a1a8c3c387ef0c761a445478a7c80d3165420b8a4b094a14fc0eb9215037e29c4511824900d2236c38286670f16204458f41bf83ae016436a81bf0d921b4c2b083f90c0e202c859835a8b2b105c52584a9094a4714249853f242a016400b814d23d2288c5408a8907e2155c3098a8300ae408c1b9908107f2038c543453fa42a294c2ca8a711516199c90a8a53082e292c2528493238a2924309853e8b2b485452981d7002e105c52581c1036a142c2528493095247145208a491466155c07c861307f242b429f80f1148e0dcc25cc88f12d211b44b141d783ae093496741d7a42a005c20b8a4b14e2288c0eb8667094a124c25c41d79446075c0a688fe83af29c40299215044e005c529854b03ae28e430a85950bee29320ebca71242a294c2a580531446089c16481d70c262b6c7f787fa8973294c58f8b4701f22ca20ddd2790a89016602c81c10daa2a3202cca5b0d9e1c1c25c8a2314e2434400b81b503760c8c3ce80590332299c57a890d1481296e367870721a2105c52584a50926296c58f46cf8e0e12e45118a7121a2105c52586cf0d92010c2528a75238a2c7457a86af163e152434e8017082e292c28484fd02e6124c58d8b128e0f12e45118a71002e105c52586cf0d921424285803d0e0e010c53a86af0926414427e81731532048438887871022293420f8a44953303dc07c8add083e2d1254bc29f20f52a3e07c878b0e2a46e4090490d846a05f44864a7f8fb22b0a53dc61314511c1e86884171496129c3834a7586464752530d0b306b9296e57a8a8114ce2c745628b1294ab155c8624707882e292c28481b50376066436486cf240914fe00b8a412046294a25cc1c10daa0adc2b086d50d9214fc8594205848e2ec20ebc50914724244524404987f22a8200bd215002e01245568b09061e2cbc54740498092005c54c8315165e29fa024c01706220c4c5978a76802f2ad420b8a4b0092005c24e890915c9005e0248ab5082e292c00b8ae50aca28e40eb8a7100b208142588ad8840b08d4029870683af081455a82ed04a241fc1048ad90086296c21c8ae2802f012410282ed0d9e06ec284850b03ae0e7c25c82510ac241fc1048015002e010c17492a30a7229d458f841308422cda25cc1d700920bb425c809514aa0a9c9b34a55944600d45389215168e2b445298b1f078e03e40ec80792352438440844b98d9e06ec0eb839f009212e4393c417094a292a25cca7100a608141769215168e29d45688a53163e0f1c021881120b62d543c08ac71fce28a411a917d0c1a0cd417241d78e4e012452a8a71144612e40eb4707a04a204225cd2c900b1075e54b825d097229d4529817d006a01ec5a380f9078e081417691a914c2092c56381d705221c1a530d07f08422c7a52aca97254a012410282ed04a241fc90a864c8e4f48fc024c20521a2142453d909114aa288c189804914c22a5c56481d90e4d2a5e10282ed0daa070414f907b151b092c15b47278a1208148688a7b2122295451183130092298457e80f90c260f1c538854b00a62a343948a3f005e46a4008808116922be2024c509040a434453d909114aa288c1898afd01f2184c1e38a710a96014c01a80491592076403c8a8d0e4e1be48d48a3e951b16bc58340498a1208148688a7b21222954511803506262bf407c8613078e29c42a5805305da4a9457c807b151a2bd43b38049160e28fc0eb805520692a36284820521a229ec8488a5514460c4c9528a8c94f72ad456b831314f529561768561040a094410480132362010c868907f238a29541898afd147e2bd45308af7078e03e42ab805707a61e0458392ab15924a942138af8951b108457c4a5585da158410282510412010c868907f1502295421c8a8c840b081417686d5038248545798ae706220c4c54b8a7d1446452415b4ab5956a0be417b820505f648545478aad24022a2a55acab5060248fe90a8b08956b0b2455a5235847248b28b1c01322c54806579828915592cbe20b84a914952ad61028ae714fe2ad45978a990512288a55ac4af14fd08161af81bf0da608141ac8fd2840b2ad4900923f0ac20bb436a81c1246a09341028209002e))) (q (q (ReplayFast.packedGroup 6 0x6fe36a800b037e36646c682831ad20af423d8fff15390af654a81bf8daa035c005829317360af455083f90526369c01992e91b9a091c96c81be85cf03a41734aa1857a066c149800b04fe35ac0438da717361b54064827b01e237040e880b9008210542148a9b1b7237242dd8fff208a47dc8c284c11b8a0fc46d3803325d237341e982470f021e0c3d087d9211a14742cb42bd80160a4c5cd86d501ae2b1c1fc82bd1b4e4ba45504ac79b8236ac3538a9f87e2461236ac6d507e61b541fc8a9e956b01041464a9fa5d209ec0cd86d500162a7c15f82bb0516482c0158aa30526369c6e683ed1b622ab659f91c695474ba45c78d991b1a365c1f68d8f0ae2015c8e387d7083e1bb46c893a707bd2a7e974827b03361b54005828b241600ac54f82931736369c6e6824715430fb48b78db0953f2e3c6cc8d8d1b2e1df46c791f9153b107c6c84a9b8016335c1498cce837f0fb46d840b1810e06fc05846d5833609ec36a804505192a660898a2c8dab09ec0cd80b700162a5413f82931b8235ac6d38415085236e436a8dc8952b002c547cd931b3210ac6c6488391060ecc45d4a5b882a3642147c90919a50a36089939c8517422c240427da66e0e020cdd0890017062413d828b04fa0a3c1468c8b1c72002c52d80c9033637d415b822903fa37bc06482b70d9a021c8898df501ae2a3c783804507ea16640788bf5073a49e40e8862325863cd49e68d64951f021c6fa80d7007e2fd402a806f0dfa4ec47f38f1b2512105478883ef1e45066e52d80c900160a3c145827d1c720a34645808704f62a3c783804507ea066a547c3f91e460ab40649343082a3ffc78d4a5b80160a3c145827d1c720a34645827b07f23c8c5478a5b1e0d2a3e20a8429016e3c6c79686d58b7613dc822400b84f6002c9df86d49493044c15b46d5851e0a2c0058df51e6209f471c828d191609ec52d8f0717ea14f652482bf1551002e547828f051609f471c82ab051a322c043827b00163c1c1f9804503374c24078400b97ea0aac798823b0336002a173c0410a79066e0748087033602a4173853d8a7a18c43b942e79a4e1b5454a82ed06120bf475f8e79068a188c17282e7020a07ba0cdc0b924c2010469386d503362a5606b886726263c42005cbf505563cc411d80871e46166407881d1082a10a405c92611e363cb402085432716349c36a839d0c461e3c00582ed24da3afa549d37f06f52a3e147828b04f60a34645827d1c72296c78382ab1e6208ec05b9257037e349c36a878f03370bb40cd41bf810e06fc0c980610385066e18482fd1d7e066c73c4a8d828a0162545c47f14cd2a2676083151a112a1e22e909494fb13ac53e4a838c860cca540c3ed1df90b86170854494fb3c7c20e8f1494ef11842404a7189ea49fa534c54f0fbf471c91187de94cf011405a4a5b808a482a52bc4170a89294e1f88458949b09fc1498d6a949700bc2484a49848e15349204a4780aa15cc91b4a458d0e0e72520c30d1b3528fe3338c8c9473112405a4a35820200a2519c2bf138128ae34284d48f6f1edc8f84a238d8a1b44303490d83021a8448f490b820a0512484c309061a370a46dd1ed11f9217e350869f1f41104e820841290731a1426d4823904e1ede876909085e31edc18482f119f91ede68882fd1cc91ec618b82a882d705ac3cec1670051101e203918c8eff050408746bba56a217c667427384e605ac89282b48d2b1b6c35d86950cd11b5e75f929d1e6a199c176831d1cf2185436b931d1e0d1b5e36b84ad1a4d1b5e3bf8f350a9641dc11386d71d7e092c6fa8bf500aa15cc48587d70f3a0fcc791479d8b123ed42cb477fa6ce4a741918ebf0dae349a3b9c06100ba01622efc1b9209e3f1c2ef845e8a7f1d5c29f83e08e530a7c86144878c26121a393cd2717ea3c4438387050f161b5c55c8f068daf2fd439386d7061a12ac79a47278e1e1bfc1fb83eb1e623c44383c24901811b5e017814d092a047c07c8f288dab4f343c746d388ce2c02367c55721a91b2618083e08d6f1dfc83c86a28cef035455546718dc62094806919a8c170c548864579881e10342db84d88a7b03a40e1405f86c2475a00bc01700bd142e00b935e8a13005c3054489802e373a0d2c0170349112600b8670882f005c9a74407802e1ec219fc0170af10a6600b913683df005c8c541c3802e37e2083c017020d070600b9138837f005c41141a3802e068a0dac0172145056600b86b681db005c7fd4069802e1b5a02cc0170385014e00b818f0c15012614f8043241611ec84a401780b2014c00b87271535005e02c8053146a012452b806914e20fc454e8057165e29dc1e0802d1456005c20b8a4b038206d428584a709262ab45518557152a1a8c07c90cf262a1e043c587872556052c3d087150fde2a4c243848920364c6495283f902b219dc36d8a9f154203b403d844901ba20e43754069965e29dc1e8802d03dd014e02981bf00d101fe309931c80d3105c5258069095229a2034c04900b2005c20b8a4b0a12129c252849314ce2c7458f906516260a648bd80f90e662cac3f787b680a7105c5258053094a2902024c049082e292c2528a4100b228d4029c017147e014c39a828b16a5014e01f87892355012636484171496129402c8017009229c40298b1100d22a82029c0590d9214f40248a712352) (ReplayFast.packedGroup 6 0x14f464d42bf8092096413d811300160c8c19081f9044e01241d091690566400c15f88cb0092002c19083a103f209ec08982b320060adc0de81b9062e062400c810f092a012413d8113056e03448b483fb07ce14c49ac841a857f0a4c1488cc51992315c5b88c3b0a964aec02a802f24821d0415f92c0874309ec0898049272d09d66e982831be9027662782951be90126005827b009202742b0824d216e401483b90531c3a09d41d084b1068114fe149829115422dc412188d6874305cc005824d04f6158405d80470056401417690b7066a414c83b8323062e0e841f082951a4e3c1c79a86b71cf109d6005809d0ac209ec1269053068241dc80290b70092387413a84b187f22bc481586c50a5e150c20d42758016027412680491c3a09ec2b080bb008e00ac80282ed216e0cd4829907706460c5c0dd82bb07c20a546938f071e6a09d473c43e1985632046468c6304eb0f84101d0af0d4506ee0c486e70fee1aba04ec1bb14fa0124005827b068209d410180471c3a181423c8fff0702296c7ec853f013a2a7213aca7d068206ec13a80490962387430284791ffe04bc52d800b04f641dc33d853f85260a445508cc5048a235a258c2ed14fa002c13d81bb04ea05cc7fc8323062e002c13d9077074214fc14a8d271e0e3cd473c80350d6d0e86149829116e2326c6648c3b0daa31b20ddca7d0016092c52d8213210e09ec5518a8d14fa0d0413d800b042e0aac10a81bb0a86084c1258a5b04ea012454d81a111562ae438383a1096228fc52688fe95732a8448083a911e52a8e0058a7d0496296c0248a9b151e2a8452682951a4e05345fa4aa185260a4461d814d16e12a6e097827584ea29f4024827b1c3a0d043028a8d08f20aec7ff8a9b153b002c13d907707412a6e005827b20ee0a548a18f068a7f32245b08c811856323463188110a7e1e02546c6e70e9b044c301427594fa084c005824b14b609d48434707852a036c5fa43a18742322a377c213210d1b5e0c486e70e9a180a13ac27b14fa0d040058217042a0aac0dd85430496296c54e90cd0c0a1b9c23c86ef0dae002c53e824b14b6085c10a8341055606ec13d8543153a181486686e708f21bbc361821300922d8400581d304ea210c0478a8c84eb27e46bb80ed190e09d461546ef84f60a4c1488535198a2dc4657934115360f1494e831f07da30ec6368ca5005e03dc0ed80570e0e100437746d7852a1b5c27583e920b12a760248a7d0016084c1258a8b9516296a0ddc2730376210a54dc2930522487252dca5b05260a4463f4a3f947e32220ddc16703752a560fe939c8daf2fd436b8f30951f220415f88fc9517236c15f88aa94fb09ec0058049051b010c1464a5b98e20a5475f4a4d96c20534615472789fa1a1497c44eb8e4e3cc2173c4eb14fa3c02024c27b0016012417380ef08f60d04465cfff07e619ee82c83a1852a4562173c0c90312010c1d080e9149a092c1098215022628b487580b905ce058402c890b11964d9c33d832c9197084c10a80c90312010c05c816100b2242c0ce824b14b6084c10a80c90312010c05c816100b2242c0b98217049606ec861908717ae3ad47608e5f1a121b5601986b68743010c0899151273509d60a688ca8093002c13d80490ac209341fc932a809309ec00586d5019211ec148829304fe012462f8cc501d62dc47ff81d1048e32bc13a907720c2204c4b183ff09ea259a13ac0c904f6002c14986d5009203ac0e892190496085c1098293052231fc843829304f6002c1488c7f04fe317c0dd83a104ea14d2024c0c90312010c0748a4d049608540898a2d21d602e401482e702c20164082819d009212c41969366949b010c06490530a4e14a40fe8a2d21d602e413c82bd00c207ba024c0e9008603240c4824b042608540898a2d21d600a405c804905ce057c0ce80591216293452dc5170a52082c253832c949b062402180b9042a00a40af8213042e092c11380d70376082c2a3908714072f8c4eaca031db11b56077827b22a21b54490c11321d509d61b588c9074e23ca0ddc27503751b5613d800b008646821d0c9d5124106ee0c481fb03750af61128161195201620dfc13b039e45d48d1419b83660672005c19b04f606fc2ee8a2d057a42e453383a107f2066c0df85dd145a0af49d8800b0daa0a4c6c68a5b1b251b566d393b31b810e860df82bd105617a4005860517322a8c1498da71736359c29e8dcc857b06fc0cd827b057a01142ee8a2d151638c215ec3a105560af41fc800b0daa2a3a441c1950322016236ac6d5037e177430386e707420aac15e85a50afe066c516800b04f60a4c5cd8dc101c638c400980a9111e090c45d8d89075249cc7df88ac8dab06fc2ee86070dce2bc41d082ab057a16942bf800b151e09ec0cd80b70b324634005829320c22e6c6e082431b1249cc1ce91651e2e11949a042bba0c20aec44143a1801629341d042bd833609ec0df85dd145a181423f80b500822a6c01592e90bd2002c85382bd0526369c5cd8dcd048e0fb46d88fe115710af65c78d97048e2a8a0dfc19b04f61b547fe81bf008a02d405c80c905791b560cd800b04f61b5406b80c9037e011454a8b8f1b320a0c6b480870172074407882e707ea0fa454d8d971b1e00bc3be4a9583360114064800b04f609fc1498d6b010e02e415ec1d12251)) (q (ReplayFast.packedGroup 6 0x18ac9dc877e8afb493c2e4447d88fa367c573822f15c911f66028e13045e27ca16ec60905ba2a142e293c708fa288c4138d6b189e01942be873b267535ae1ad81b10539209e1a2916885bb11fc30481e32676171416e82d11ade02ac0528ca91ad6288c10e835a85bb171499d8ff10c12078c05586190b3a1684104882705ba15146e2c26f054536e65ee82391b05316e62d8429085e3b3a413c5c50c124cec05281e3015632a46b5847f14460d6c30c8ff10b4208242cc8af1015a4b0c41382a31ffe0ab426e917709fa046c1fb84b69b3f367c20c823904522e9a39dc5a10e75366e47d8373141d363e6c1922d1d8d35ae2e28345217135a64df83b11251359686c8f6c9ab740842e44c5b9dd63b1c21a8ee696833b0c62d8de28b8b18642e2880b08fe3fc485c85990c1242a499d90e915e217746278fdb150a4d642bf829f22ce02b45a0930307ee2ca441c8c57126a297c4b48d7d04722f5a657c41f1db9318e75f8eb908563ad2170c18905c20e7a62fcbdd045e379262bcef31d9610ac77342d785ae0e6a627c60904d643a2604c16714652ec675e824717ad207602a857310392e7e5ec843917c52d561f98c7696a7394c8a04b499ffe0a825a3c929137e0e8c4f64b4582ce35ba5a0c61906fd0b8613782e107392a3e54783308f271e4c4db4b3fa3fe4ea259cc9c5079a26f259bcfff05452b1e2eb8ac6965f2cb45b3841f16e12cb621c842118112cae0838d6e96534be427e4b238472371a590c4ed09de24ba223c6df088e144a304cff10c12002c2d2893e963f084c1bd4b1da4e22672589c86f171a08bc6ad4b118dce1aca310c621021d21be1148239046e2e7a304c5c50c1121ae2d085448827104c2a2460988fe18223cac0a3015200a2304cff107ee2bc47f8859d0b42089c0778ab90b3218248b390e922a21e543938db5047219c65728c0510d619c23cac5432622427a338c41917f118263048589001623844c4899b132e290c11786708c13044c005847f0c12265c470898913361b6437381cd133a21bc3ca87c510ca24624c7c3ab131d2c36092812b00512c2e7918c8508723c02584cebd1afa09045eb4b07895a12ac99c4b01885610cc640438d878a0e3257ecbe71d6a053468d4af997ce08d46f548ff82d2135a346c3ad12350dbe3468af886db2f7c77882411b090d861b6836106de23fa1b0c36113852be697c84da86c30dcc473405f86c2017a557cbf717ce2dec8ce8bc48e7308d42b98739155d2bde29883e695eb0d6c9e4835c95e710646564aed99520dfa523c235148d2ba6017910695cf38346ff4ae590d63002571c37312592b7e21584191dfd27ce6fd841f1c150ea64f98923075224ba56ec40f08352b6e0c4802895b318546e14369a2b2109c7e1405f80be0da44e149f387660e9c4f94909876627121d7c41705320cc21d6c3ad075e24ba062c0c520850a3e14789090616353a56bc13b23e6468a568d17920152b26258835c958f16f42a24ab98ac2414a551c6e10cdd2a862ab855b25de374254ec561226918c60208630823b053408e47a59ab23eb47d38f8f0f4a3aca54dc12900512a563658a948f4b03dc933861b0f492a562de84b0951f47c425b4a8b8dce180a53ec5870a89296e22480b8949b105c83e4171946611240b84a3381d2039c02c49fb9b1635b41808ccc93bb13f42498688857f362415f8d16936b49849914903817e1c6a465c34d00d122ae087802884eb277413a8a0e90b71d943dac9c311da468c4da46d5839a220233dc85b07f51976021939a8cb715c4980453f8086482a29ec9fb1a8913ae6168c3b083e30c2258c65d0cb6151213cc2790a720baa1a0c47106810e862db8068868311cc45f42bf85fa39a215dc5290a2d0a4e7e292e284ff14a4829427586d623ea105c92b074e27ba0fec90302410276019854d25b1022e2758ebe809346dc63c400b801609ec0459077009241ec802809c8093002c045827b04ea417402385610092082c0fe90771c3a1674415900b037a09fc52d880b0a7e1ed484f867a84ff09ec02482750116002c10581fd1c3a4174023900b037206cc0cc801520ee0c8c0dd82bb276219ea13ac08b04f6002c1059077013907f60c480c9056e07f46f780bb002a444c90c92788417022c005827b0086414c02481fd056e032454a408b841609fc0458275001609ec14985610b4a44d42728a32852709d402482588417012413a827f04f6002c518820a85230494062427f84fe002c0fc808b009209ec08981890522049400c427f801607e4024827b0742491213ac00b04f609441499367013a09ec005829326ce09440248043041607f413f82748527012413d811305260aca14ac59926f90a4e13d811300160c840fc808b009209fc148c189056e0064141c1b3232909fe9cb920a813b012414888ab013a12c414a8f310a7a3c1a13ac04904fe09d446583410a7a38dc1418f3084ff09fc1498dd71cb62efc29e8e4681170124005827b057e09442d283a10daa022c519ca5b151e09ec9568fd906e228ca045c27b02260adc06882b30116002c4218879151528fe1fc80ee91972fd41418bb6868338bc1418f06857f0e8415f827b00164d9c02491690daa0d047ff82910cf522ae5fa829516c11c1e7ff841a8dab010c80c44b1991214f4640429185260a445b88cc518ae) (q (ReplayFast.packedGroup 6 0x211c4f38659143d440618783111a6d43463139188a15f3c049168d92872f01641cb900ca13732a41ae507582fa32fa837c87b0ab2153c7b34a6189622982537ca6f137d21864e689d287b7059426b410b87b62182048c10b0121372e3cb84428c330cc425b8619151d00e601c8c4687b70f6c6e582f71d59371e7ed8fb28843108421c8f8a930f41d4600843b16c5260e11e82491b8d237e4e189871306114446f4ba5a38e165c2b98ba486cb0d9450b436fa5223ffc0b7836ea09301542b9909aa087244404d888e9e2b3c544cb4cad995a107c64c4f1594220ecc4944ef5a0de3aea772c40909613b7e5eb80db18e13b4e769830d05ea33da769cd2905e639ea2e3c5c70c752ba601e803316f5081e10386ae9557036c60a4a69a2022592440c6670a962ba22dcc881111d0e5677a8efb0d3e3bca1abc3950b7109c67808f15083e3c8a013c02704e2096440591c122350b9e21c8bfc84e31694534802703120d84405859d0b420fe41f8916d15e2288c1ad8357037a0b4c55585d70a8a09c438382a684e30d844058357059e0d6c0a18ecb04e22b9c021886f054643149988fff05cd29a6769825914d13b4e0138de98b4a2b92534cae5004f009c821882a804f009c16e8a690a7e20aa6f1c549180929a630283ed08f2379c005882b25d217a47ff90d114d22f645a0c41f17b529a65348ecd1afe3b0c59ed0af238d2c4e0cb90fc94d3107c76f8ed314d23602013c3f9004d1e363c68b3c804f2c4c16e83f1004e3b1c5ee8eeb1d7200cc31090491a22154c253849307a63bb477287870fde2b3a013c02701c62f642158be2804f09ec31085e9094e2d042158de9004d2d066f18b4096270fe499f85a515722c4c874c00b127d181e0898606a1cf2e7c5af428181b60a02870c3011cc10dc64df88fb06e2283a45cc8b921b3436421b84391de5436663f843518f5410e99f8c7708f23ffa7ddc91901362262770cfbb19023c1c21d8f0299eb0bec1898cf49d8b0c4c8214caf9dc23b1421a8caea1ab049c0c7801700513b867678ef3083a3b82869c48d13e9434676c8ef71d9e2f8c5348d88a19f25344ab83a512dd21f60e781c910f9431625484a7066542e602190baa137426c2cb50b78c7e19142a250afa6de1f82765c0af014e3592762cecb08463b12856c1d3089202ca45ccecf1d9610ec639488191722202854c92d06e61132851c0e3118142262ee8dcea0f309c4059506f9d6a10d475f50618656489c19945bd824a0562138c08904e216f282dc23704862e52829c0432075356e2a98d5b07a54126824933f032e1882827c5dd003137a65f1822f1bd1378e5ec822f1bc541263478849267d410e34e8b1aa08310ec63c470b8e1607b2347ca851d9e4cf4763444d889a24020e0d09f0382150a2dcc5b90d1d2e260cb80b6857348b475a427784ee0ae2437cb1310de2e2281ac33f0a8940be25883569597111456550258aca414a31ec54d0aa63bda31bc033007a2de228cc63d0a3218da810c5612165009e5f18ed91d9e3bec02b8026953704c454d501986223ae2544ca891af9403608282e8a007166c22c49f1885a3c1a496c92d13e20eac50b4c4b98961e741cc4ffd9af226527b0c6a123dd29be4f683a51421205e40b8a6f1ec1286e23a8a1a91633ff4239846511613ff69cf88b49ec34d847b08433192d3fee13584b094fb37bc15c826b096229f27b1cf631b453fe65148e54938f11c423389c695b32b646b94f639ec60bfc74246bba7961aea7f8cd6b1b2d2cee8378b3a9fc33f8464b818118593f860c1817d1a613f1e169921e9f8b11c452f4fc382d213727dfc29f21493db66b7810506612a563688a949dbb044c15a4edb82264e6a729c03d21a531463689396934311944d0453d820a00a2105c20b133113ae275853d084e10e4696410980163142082c109020a016259dcda11676311a726c60b1ee9314611d922c874316d41d042df85be0d72448c89108e611c444949c993a211944e4436186c2235c9e1896c962b2c546284e379e3e32d40be8d489c6346143834e1d92f249fa709cfff054d313662691849c1b42cc9cb4d9f84d6367a705c96b24ea284a6fccfff21d537968c28ffe83af14cc0eb4a2b891628aa6ebcfb3090109b60f0810d23e209b40144dd38b36117a6e8cdef056d373e8bf8b2695eb0b3c1ce86cb15e9367e10f85449b3712c46b2435599520d526bac6d106b935ae6b5830f05ee340a6b5ce7705fa34926b4c7a124a5252e02a894a84ab0dd412a4b1d85f6457a460c00b11810eb61d68b1c8d6f00f435b4019a3a20062658c529205d2c960c48b248d0f062465842c380160b0a163c00b058d0b1600582c485af1a1c16b453f853e14fa139c0cd04e5316e23790e698af06242a246bf8dc21afa627c00b209120de00588368e430eac3904c05846a490216dc1e305b52b9e86c8e4c95cb002c87248b986e622e2563c30f06223462542ca8508563b6a542cee1082a3baa170c16705c127ce09790fc8c43316c62b4619a5224242137d1f104de4c6a304c189158d0a3e14791ca8b8b188c310447f9ad228421edc31105f635d216ec47f14463fc42ce93030b322bc430c85c505ba182499d80ab014a209c1c0818921d2313c2ee917f164e0a7c1ed8544904f0d6486c8ca88e77366c4b444db89ba126c26d43db87b6) (ReplayFast.packedGroup 6 0x289c07244438b42110c34e8f5d1e8635e48f045a18f1e20443c187d9238e36746d8448f8bae16842ce848f03120dfc27182d3054609ac2a244e38552465c4f98330891f175c1fc85a10b3a0fc433b831703fe0a241bf84e3096e123c14f893c891f062489c848f0a89138e5118af10312124c271862b0a8a44e414f90790c1213dc828513984d60a9a70bcf1f1f363e6474e8b1d1c9d175e30283ed0bad2a9689c92ea8baf06242eb82a90ad2465c4f98331266e0dfc1698aa50b0e2eb657585448baf0c5c8e085d715a20dfa455ce17048e08c45d645d7862e07fc8ee91c106fe175c315848f891e42222ebc34b062e0c840ff82010312175c4558d9f0e3e0a9a5fccbf91806091c7b34bf9a3de091c7438bf91e0947be6008bc717ce47a658e8bb8a3af2f4c21a8bcea3ab3d9c7438bf99c8a2c747b24833980220cc5fc50ad886a107c6a048ab8312124c4558d9f054d2cb659684eb0c9a2d348ea48ab831242b40ca819108921dcc4554b2d89d619348ea803d07a61e043ab86c9165a091c2108c6a965b2cb45ae51d5a3a2091c64c8f5b1e0a2b147b251d198022fe42138b62947302dc0ca8a389213084c8b4468d92121a328e5ca8704ad273627689cc912f311c65d831518651b560e786d490ff225c45191cb10fd263656b85fb1319472e971889e9887325408a8c42a38b15e426b51b1a14e4d6c15950d18026007422f4e619da20bfc730505ba1a219ea5cbcb97183a0bfc5e749398b2a07b2430c93910c136e682d8db896472c8c60c4b0987ea096a2c3c6c50b0d273e168908885732c2415c49cd89c2282a49cc9cd09c2273a49acbf3045e37ca499c49d021d13a627489351272139c499518f89560fea5a4d04716913b4e769834f21591e761cc92650f39289e0d5918e924f24b42268d3f00da45cc38d8926927b177438f412b825604948444937926e24f42778a269b9f373c8d88d9e923b13b4279891ca36f13f40b48726a363123c3bf51af944a429a5bac23b048e2dd28d5d185068146a67ff8d5d230946760308018a3372dec6928241199d260e52f8473195508fe4c18c19047e2e5a8c9c3e31ba523368c988cca3073dc46078dbd24863e5a40ec22f1039101e20391a6801308c40045165a3062582869c18922c913a627784e89ba306246e842558312095258ec287163932c627b90d284ef033413b4aeb831232c251ac1e314690af60ef82bc82e303a40b8481d8bee2072029c1af00a5173e1808aea8b9b17342e7872aa007400c22d82d9019d46562cf8544a31b258496182eea1a3167c1fd858504ad117e1f2845e8c534afc978889f08de267a086c10d0c522b1a0cfc161033d38de00a92c48307060c71b4d5d87e2096a4acca6b12b10b8e0808d5d21a20b8a8c5c1b9105945fe00592aea133044c159505f88e64262060c02f0182417c3515037890240da43ec1cd10f945f60058c20a033406423884731141406644f847513453cbe12d8d8b98820dea666c00b130929261098a48958f21dc6f782b4951345fc10e86d11ac929063b9822492c325847978a891482333a544c307060a33624b0ca89158e362c1898ccc88c340649e783070616364a1d8c3b112c20e8c48b43ef87de11828afd0b322bd21be52c90b310dd40669e790191b0545ee6be910d1d690ae615c8d7c9e5f0c24181830b1a513b4e7de890b21591f3676987cc9b2b1b842ff4c4b820a0b8a274c4f309d11d2e6918d95062a3cba38fca2d056a200c05944118046043c246841084470b5c62582230a8912fe6f782d1003109b632a813d0e3e12fa10dc26d04364c6a0c1c1830e9545e635d93ba8f371e6c50a4aab955632ea837c215164d29de1f48a7682b3049c0ac4da9a4da14cc939487ba0de21ec6d4854b1b4919ce8b4867281a7034c23884731189117e067845ea2eb346c18a8f08a01309a48764673a01219ca8b6c1b3056d421684284ca8ceb195c33a50fb8d0e43ec87650d583e6095a70bcc19045e385a510c19321a913a62748a209c2b30541178e14845308bc1148b94830706040c18c32a2cf117c2ef819aa2cb3f7c512515f8bca0aca8acc2ed06f543b643b82b0976708c41238bb2992f072428a4a8f951e43b44f34c49848e08ec5cb483f839a20fa085c10b192e036c6244c9797fa44345cb4c49989232fc0848c96a287005410451418dc619aa89cc24704762e42865d0cb10212a1e54383fa84bf0e1412f50099ffe402289bd08b24fe3eca6f6c033007a2dd2062d219018a37b2894c04d164d375e1f68dd6a24b0784155821504d214f288dc0a7015e00a2883ca931e0542160209323258603fc1cc4fc5a64640c407e80ff14653c0e12b838082b7056c5584df1869a0dea233c7d126621e6c160923286830d042334c418426095a5a3cc41168d2cfe27d81a09593485c84280fd06b92aa690d8ac906f528960dc81b303310b7e125928305bd0316093812d0189286e6f88bf11e062aa4795490f85661a1c15886d10d9a21dc080926a917f21dc15a42df8d0e0ac40de82df10ed22f6948926508210ec61d888bc8f27365c8868f0489971e4c59f84ca8f271e4c26548bd874a243a233ca1b117a119c45f48c39f8a1f42069c8c308ea2892067c0cf01a5310623889d8834b04140d24a1f988248b464049e7a5420cc22c3c6c70b0d211e8dd837e8cb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c1ba822705ba35bc16a82d9164a151c2b483d1124e297c49687d1089a230c97f883f233e278c3e184ed0b82372a493c2a304f60bb449383eb1bc9249e06b8a09058e1d4439781eb124e364a4e9c35706610abe25283fa811f275c4e982af06ae0cc407480e702260dd41ab8257042a43ac047890b1465275e15789d301d2039c1ab825703be08547b6461991c2266c34a8f14855f0d5c12b822707da11ec00583f30c323ffc15790ea93a70d5c6c5461981ae228c32684eb188a18643058057191e3cdc2138f40939317dc1634925932624941d389e8938f002c504893c934717dc60c435784964efc1ab89a1853e092c852498d9ade0fb44164357a1ba263214cc29906ae01a24c6c98d04962174409498f931e26724c6c24b277e07cc0ee824b054e03bc062847b1ffe262c37bc9dd0ded262e2d8939693070f0c02b92e680b7016c819497b96ba4e1c5e9494f9dca2a5249ec2dd133124de125907a845308a46b149279b2210646cc43e7a3760f9a48fcdb31b41247647c897f0dca25ea451cb2f23a118ae0c48345043a2cac315489d84960a7c15843cb97de0f2c5f348679f4632f421d8fa487273e5c6078f7110ce36f21b6caa120c901960ef8065005109e65a685490aa23d9a11fc23f06d9023e0478105072609e244aceaf084231aa43fc3011e6521f6187910c90f72d343468f670aa23d92346c5490a963da22eccd3506263da20b8c6b50bb213d40b843ad875a1a32287c91d0a1d219660a8b9505fe2f2a23ec47d172e015c7b18b97245a42049778dc890772e4c5cd468d8d1a2612178c2f11075208e7cf8e511f3a3a7c58e8f208f2735ac66a8ff08cb7196c65684218842109c7a546f789960da236bc01b15ed1abe36286cb227a12d4357436986d24162369c5570ded19de33b8c99198a10d465f46778cee3d9421b8fa88cef10ec21c8f5e8cb73fb42108cc48c331564477458798922c8a287c91f09de274a271c9c7139111f67488daf05fe3de2221cd6f10610dbe36989a1134503ae6b780ea8217042c0e588b4867b224c2e0889484ef06f408780ce817b09dc1b7833d0b4a02f41bd8fb70312095c90b8ff715c10dbe19e85a5017a0dec62085a504964704568433d817a0e0213bc277017a18142d2838084ef02f41fc833d04ee495c1c0837b0bba2a4c6208043003109de1fc833d151a09dc1fc91c1017a0e041bd8a9315c22b4484884b7144a13f213bc47906de02f419e83f906f61d3436391c123ba2a4c9a9827715a214e49d889f905d10e3627b81a0868f010c104433d87f202f419e838106f617745498c41053e0aca19ec0bd067a0e041bd8a2515c10cf61fc91dd21560cf41fc80bd07020dec1c685e9017a09ec1fc83ed06f60e048ee833d068e12dc8e0882315262b421a3cfbd0312124c1a3838d811202cc0218c40868f13f4260822713ba3f0c265802b008621ec12b83450d761e4c271838d1e121854736433d87f2477485583f92382477419e85dd00d10cf61fc80bd23ba0fb423c833d054e3ffc409433d87020dec0c482a705523ec47ff81f703ea161c594918b236d042e36a88fa817b0cf408585a506fe02f4578850f08862ae41a3812f13ce4ce4878808908f90d1e287833d025e02f422181950216169455c837f06620d1c224933908fb002c9d8847d127d143e19e9239067a042c05e83f109ee19dc5a5841a867b110c05b80bd102e143c08585a507e2162437380bd088613f4718835f00164a44470893f067a260c247450f888602f4303448f9602196a19ed03f00da227c451889d10fa2872085c605017b0fe4231844306be062405e8569091e0dd419e81110952126418c812f129e1aa405b86b504ae180c005820d0db2238443f810b1316263449b433d817a0cc4247837507f211e4231844306be095c10686d7016e469c485850f00160cf443f450f9ffe0aac4418a8e867b0cc4164861909be23844c581cb132e143c3e28765067a262236bc3f9091e02f412b820d0dae0dd4113887b08f2118c221800b10fe249c7ff8a8f092621940b982ed09d6311488691d101b6310a493c619235e219623c846309fa23841b788651f76287a432cf150a6a1a569718988891f0fe405e84790886123c2548499063204bc0948131016e15a40c491c123ba18ac4098fff158d123e1bf83f9017a110c99c8b9921d10f8687f8864817b110c05e80430a7e02d4141c083214d02f61fc8317064211e4231844306be0a0c19a8375017a3ffc409800b09262cb449f40bda3ba1b5c176800b0736429c05e90d3127e2fe42478ae91f760f82141c3f906420dfc12581f905064eac41542838506124c4094283a3ba1b5c25b904f20160a0c6bb465b93e2322a304ccdd087230922ebd1d51e09123e52f89271955110e24785a523ba47042ee80690db2110a2d0c3c30cb5138e3c783d30f021e0c3d087d9238e35c49298dac8887123c2d291dd2156181423c90d503e60dd413d82a90546465c27189f304ba3ffc5478493088602bc0ca91248887137c16480950b4a18141f6846323ba0dd411385e906be3b4c91e84fd13ba2ca401582eb09820554306887b05da110c3c9838d0f1e16845c7438d9b1a3bfc77e8f070ae20e32221c6a905da24b42268a5f195620fc88789e30f8a1f043e188090ed61e5c2eb8443143a1a541c889d68baf) (ReplayFast.packedGroup 6 0x17dc602483180860d1c2948435083e3ab474c8089208a13dc059482da70e31ba046c08d102b31bc3efd3871d651ec6266927e811b023475887b10fa30fe475147b19d6610ac745808d07ee3ac2046cbd50642341c0178eb30a92023474583f31d4608143c8c3eb1d2902367598bd5048e1624021832103ba10ac21a841f1d463ab474c80890f2207cc10580b303220654576805909ee02323c8c0b505ba014c36f4729a30a18a236fc00b14b918ae5d98b4e89f31b9c5a8435b8ee64d42145c67907564f1211fcc6d14e630ea0d1c6df06b6068c27d88b883470a2c96b835b0e521b7c29b827b015a029c31584fb227a32bc0d1844508a608fc2b2834709f23b345ec8ec30ae249dc7fa8ac289f3089c31e84351de22f7c76b85f70fbd08fe27c84351de22f7c11f8d85106a3b5a27ccecd17b23b0c0ad8d7e85170d6c14584f88c5713ec31044f98dbe3b3c27d90d88517029c36f835b1d9e0a2c542862109f24e22145c35b015a2f8c36f85371d7e3b3c96b8729051618ac6c4825b09024eec1f6913f226e0bdc27c90071cd10a2e77b82470c7a14fc14587df07da3b62145c5e90515068e24081a3081d1d563e6874b99ea205468c435b8e520d6c843467f8cfe44221adc72909f644f41b082131d963f241ad472989f611aa393c6470c822c92385c18916a51b7e25592d68d5f343c73182fd1b0114de29b92d68b3f0fe452943ef87de1e4229bc59f09f63f0495b85370d5e093415b46af8552167e35785370e1606242ae859f09f602bc053913d0dbe426c1bd8641175919b6336919e8e1714dc27d870b03e61abc95b872905651c2e35782530a6d1b7e35781890aba14dc2cf862317590bae014821905d51abe29b824d054606242cf826b216d14de96b84af0a6d19ce8b390468a6f19cc36f80af25ae15740538189166217942d390b30d5e4f4c29b916d0339008636280208dbf2cfc27d9239207a0aa2359c33f0b4d1abe35686ab082e40d2339c6e703121fdc27d86b28cb730041178dfe8c63360420f8d8885ab440416a45378372057c29b462b8bba13ec54586e7031242f230cc5550e15158e0f9880a8a8f4d7429ad0ad1a62108c696450f99f6107c67c444f86f620b41c0440381f200bc2b886ed0f4217343959277211a100c061844e89cb2f4c5e2869d17a9138e1e38a7a817b0b7405e44dd87fe316a262c13d097e1b7c0e685150f8a1eb48df8809064e19548b98a1d14d61314467806b0a96471c07c91ea897f01b41b9930483fb185407b81fc8963065c7e242658b5e099202dc57700b512267ab8f4508463d4a23ec435156511362c5863488430b7444740b1855602c21f3c0311f9d0d76180911886af1b8c41f409b838e026c0c3434d94d22552105c20b09ca0624078820b03a202a407380a3069a32a451981ef02c2087497a420b801603c41ab92e1069a0d7402983e7062e41dc231893f0d521ad426f92e105da0b749cb90eb2432083484e854308f60da4275864d11463c5c29a820b124a091c9b283cf112a1f1413c84210c2a1d9496f8c9887cf4b8499c939686bb4e5c9cd804326710d5e029837f05ba1ba407883e7031211ec1ae89211ffe002c9e08357043e41dc49f8813114613f4123865b0d090d76074835c87cf03c4029837f26724efa1aec1130cba04e21abc11311964f02137c045273503c6078834d055208040ff883124320a9c3d8826e869b014c1bf426f831209ac13742db8ac6389a148c935048e08c45d040f180a60dfc1f980c9031202ac074829104020a7c85290eb069a1b34078429183120cc42b4933905a612fa137c4b106ba0ab46e740f18c5637ba062c6c5276d023e37184e280a7023c0298a3e811f06240788053011e0dec137824b018a3144564426f9b1603c602980ef011e014c190813102520aa423d83f30952204c7ff80c7822622fa029c053011e031c14880f100a6093c04780c7044e0104056932302064b0c14482a3275609ec35c859906f60d7436886af109a09ba078c053018e023c0788291a2a226d2078c053018e023c0568d8b049607dc14f835700824b0c8b186b90312035c1bd8ac907ce1abc4a7908509fa13a41f58a1a80a7031c0c4808f0082039c0748fc500a601640518ca906f5031e078824f277e0b6c078824f011e029435c818915360fc406340f1811e113416d83210312010407881d10172021c256905a81e3010435c80f10522296a226c2db011e010405290d5025201941abc4ad07f50b6e1fc808f01ce03a4190837504ae0b6c318877309110b6e12b80e701d203b40c482151add09be71b82dd01ae12a41fb83f1238a15e422684e908f9023e0478a3f011e093c9df808f049e262c137808f06ae0944151824f27560dec1fb82510b3e168c12786b90b3202ac056818905ba0fc439380c713b620e422682db09d2132c3a5426f811e0944127837513160a8c2cf85a3066209bc05683f707f216649cb86730d9a137427e84b685b70a8c0c48dc505b629142a244e38dca269a226c50f09c645aa1abc3f9011d0b568ba8d8c83831d54163408f86ae31041bd81c1011e0d5c35a84a520b613d4252927f239507064e9808f06ae0dd416e825701de16648a8820d042e1ba416a81c1138e113400586188383117484585e714da15a40e0444d80160dba16ac0ef012a095c10a91510192)) (q (ReplayFast.packedGroup 6 0xe2e2158429082a3e221bbc5a323290d9e029837686ab2854278892a86730b64195433781923742171c5e51c19081e2cd884c83830324592415da2d216148c2415982b2353c6ac815d085634da0accb8707da34f41718d5902ba34dc0ac80330bee1df4565822282bb0fdc5c381c101c605720e0cd571ab2081c12385f70a92471c0e087e0840f0fac69e415d87e6353a0accb871ab2081c61e81591aae18145a18d3d08720572103cd59040e351c19c833707ea10646a74339840e351c6ac9281083e34da103c20719b2010c0058d59170e0b742f4808902b2355c30282470a9214fc0598cf31a5216bc19b83e908f234f420691c709ee1f6c7b08d52866f35640ac86051aae15245c382470bd234dc01983ed155a34f20acc3f71ab234dc2158158840f081c69b83f700162e1c2f48d570c0a12c41f48d3c840f35642158d4f040e0b8e1fc8d56840f002c1038b86850700fc2a7800b047624e2111c54d048e4d5c93b42078bd212c41f68d3c83970bb41c041858482015c01883e703da23bc92184b103961cb4370922526e105761f48d3682b30fe46a740d1884e3dfa063d3af11cd01767de805d00c2220a062c6cd13ea244a035c06b016e062403580c50326063c7ef8125063a010406881c3018d03463b98185159a0062062c53f00d6495c02080c500d641ec12590ec818b01ac94e9367226a14ac062819720f628c40ac917d01a105660c781930ee601041e482e3231228d41a78083072d034635a800b202a3bd2062c06b016d01fe2f0867e80d701ac0f9903100820a7c0ac812721d901ae141829f03120104834879d0642080418e806b00fe03440ae80c508ce20b4103415d8f3a0a0c0ae8207818a1e6a0aec04103120a7c3ce832104020c7403580d100fe0a0c0ae418da1662cc4817415d9c1616e4348809502221cec23b815d26620634488415d9c160b042dc40d18de6088c0ae407f8082029c2de835480d71e7418e832105da41a4141829f0312010410380c521160344233879b105a01ac79a8bf70486223c4b580e30bee3c941fc8f3280d71a9403f83370c2a01ac5f88f2d048617044b5406ba1621a6c5fa8243111e038c0358f2320460fcc78343379cf21a6c73a407fa162044426f84b3093e0cdc2728e6d00fe39ca19bd0b10d4a454c1b3888f12d6258c36e85070ba202fc4aa895712220efc19b83390cf21f4c1c5872086cf090c1b383ca905b0e5425988511d6d081e3ce82830b7a081a3ced06905061e7481881970d6a0ddc02f83950f351e763ce815920611e761c0829f25063b2c56440d18f3a03443a2428385060a7c0ac882a85070a7c14190fc872b0e547608ebb0d363afa40ac247238d139e13482ad0da24a1c0fa8d6488d3011485d446588d2227c232889a88d311a4239899e89c31384273897c85c7058c17183988fbf1cec2388e0a8fa32f9417f8bc28f23014c12d475d8aae18ea3a8c2dd0d4d1ac60298380891f0714470416b82d6425a110c48f1615081e1038b51040241a4023890f04ce41540628321025e119c5eb8edf1bc208bc447420796a20804190831d03ba2bac817880a818b41a45a881dd063a08043588201063a011c0ee8129003222fc593826b04421ad41038545093e0312358cdef0d62127c3ae4745a28e42822fecbb1048a090c5f9423d83e6469211ac113003101be11a806e823b002c11c88ee813f08f4184811c811b002c07188ee80eb023475880750bee3aca03ac0751af60234758809f02123a2a04fc08d1d62002c03a8d7b013e2f5425883e91d29027e04f8ea301c62f5204fc0751af60234758823b00161d14745809f0e621d4c5ea87b91d2a0b1c2fe83ed1d451d165ea80751af60234758800b0f721e422cac05726d102365ea808d00ea35ec11c800b0ab60fe41f88ea31d2a038c47a44b18a9e090459e40ed8a9e1654959408d87ee3a2a03ac4b11cf603b40468e6b0016044c4c283051a0e2a7403a8eb11d6617dc4cc91c122ba404a258ce7b01da1f7c6378043053e12c4758856120a609345ea808d1cd603b44878d07060a4e52258c74509623a2a3a2ceb30bee1624940808d1cd603b473d8eb313820c1468384b31d5a1ad43508a1489631f7c63780ed011a39ac2c48e7b053e010c25891c123ba42ac1cd84cb014e209c84344b181da3acc2fb808d1cd6270418284b11a0d05b60ee820103fe09a44348d9e81db3acc4168eb302da0b743a280ed03e60934758817180163772076c16d05ba010c759808d1cd603b482e88151d6103b60b6875101ce03a40468e6b17aa090c3a282dd1d660774056829f065a03b44b58d6f0b8201840b8896e8ea30234735816d17aa090c16e8eb31d4617e44b547458e8a05b416e8eb3001626642fb85f90fa23ac23a2cfbf02db010c046816d04020a7c196890f1d6605b414f808d03e62f5419685bd1cd6389413d8243111e038c75188491d3220143a28751058a17dc75883f5083e3a2a40ac2450dbd05b6046832d00863acc05a8b8901123ab42118e98811b02345ea8eb302da0a247588549106a3acc0b6808d09634e1c215843518de3a8c2588eac82db02345ea8eb3102a010c4188eb10a9205b441ace8b0ece20d2418c251207505b640a8d07011a2f54759883105ba014c83d80ad048e17dc0b648319d66154c40a8bd5011a20c412588359bbe) (ReplayFast.packedGroup 6 0x7cc44942bb8d3e17b213bc29f057505a62b0825102ba0c8c190831703ba0fc41fb8d3507f2353420a842d0852351461d8d51008602f40eb8b31208e14848fb82771ba505760ae843906420c5c2268c290646056423e8169163a309a0b4c321062e1134614815d091613ac191815908fa1a7493f84c102b21544176863b0ff21e849298c35099a10d461b415d891613ac22683230642056423e869d062e0bb40b48c2d18522c74613815d07d23ffc6178b57088a0fd402b85c3187105760b48321089a30b4191815908fa0c5c6148b1d02ba309a0b4c16907e605a42528321086610ec6a44169864205a42198d2e82d30c840b48d3316fa2d0c1f68d2a82d30c8421983f91a5d0576275804b8b76012c18b832103ba024c7ff927f275605742f390d1230a05a4125806523221042245c44d06460c840ac83170c2a122a275c44d064213ac22683210a1e106421383f31865143e190844d186210ec2528d4089174e1c614444d86460c840ac847d0d3a002c18b82ed091614d422685670936183c292865d19f633fc2d686130af9113624583230642056423e800b062e0bb422682510ac21f4c287858d0b5e1b543f193630bd2457a2c6cce7083e338a226c48b00860c8c190815908fa1a740058551062e0bb4068850f03b61854226829f010e14fc30780b905ba014c29481730a2e0e0c8c083b91292215c4d487750b7e1632226c6150d3a154417687db1a5a338c71e83850daa16cc3f187f9089a4d8a3edc2ed083e339c2d786d50fc617dc9b146d58e861d5c36a47d384a2415a36ac61524a114d6191848b0642056423e800b062e0bb429a85670c1e149432e8cfb0846340232ec69d0c2a2c742be85ad19cd183e29f805320a914962fb85f90a4a2c7467e83f51a05149667483f519dd134e30a863a891711f400583230642056418b82ed0f7e134c2928b1d091633bc2fc83f919d11496190831709a6340c1fc8cfd07ee10ac67c44d3862e1efc191832102b211f434e800b05da17dc2458cdf0b5e4d8c2be87eb0c261e2467f849516ee204467c448b8112010c34e855103ba185458e863b0afa1fe42d486ed0f42411482384c124a633ac26684d3091612346768029086a10bc0278ce319d2159c1f4901f2426339223ec00b06460c840ac831705da33dc30a860f0cba347c36a8d2508fa346c29285f70afa1a6c3e7c4a51a4515f62a8857d0c751f26533805320ed1efe14f85bb1c3a145a23ecb7b19ee18540ed847d0a4b16a42d7904519c225e414f851688fb11f42158d2088fb0f042a882470bee0fb468e85710a4a11f236ac32107ee346c331c42b07f2348232ec3210cba0fcc20c8d208cbb107c68d460f864219743078d1a8cbb0c8461584a50876348a307c321087230aa2f6c63b218e20422e3cbe7050e2ee228ccb8517a6308c35b8c0089771f2464b444b899607cc998431584f210cc1f583f31ee509e62528cbf085e0fcc65b41f186de0b7423240d18daa107c21381f119320fcc06841f1820e155436a841f0bae001401580411a660c5413c8f67001607c439987ef089602a425d444b800a00ac08385550daa107c2eb84191eaa01046998315001607c439887e704f23d9c2d68f0526c617a46eb4315861e3c1213cc4a70895001636a841f0bae001413c844a800b1b5420f85d716322c5c08385ad0cba34cc18a8bff0b8e05cc782829720521a7439a87330e621c4c3f787e7000a207c28c9363029a184430786e10bda1f3c4038aa28b8f171c76d44bb820e0c5436a841f0976112a2e3c6d5083e175c32e8d33020e09ec3df87330fde112c18a84bb8aaa124c7ad85c72632130425d465d8952112a2ebc4a5089516060599197016d112e36a8419083e108c22541078daa106420f8423020e112e7cb83f31ebd0f2607b86151209041e36a841f094a369404184a91a65020e36a841f084e326420c8f551e0a041c0418ecd060a14fc722828717fe05341bcc2430791020e5ff8f0501060c4c13cc4a71ecd020e017853f0086020c113822f14ea37f413c805d02e648f42eb83171b51020e782853f1c8a0a1c04085ad010605cc25382799e0a3d9c13c869d1636124c7ad40838a7e391402180b31f7a020c1f68f3f00b637f412583790b020d142eb4107883e109c64c84191eaa010c1e280e717fe041c14f80a51c8a0204225865d06f20ac232ec00b1e0a3b340a68243060a0f22225cbff005e039c074804303ba124c7b38e4503b23c147ad85d701f22b3c08287f9089600a2083cbff005e039c0748f05008607743318113146619740b980a30fa63d9c13c869d06262c6c7ad8107233a00a23e9c00b204a430c11382ed06463b340a683c88cbb044c32e46d58daa3d2c21a8f870952350c2a9803d07a61e1c3f78f87094e124c7c68f85159e3c6236ac6d507e63dfa36ad3a3085e12947c345c7862a154430990170f4e1e8439b87f90b8e1efa068c0d108662bca068c0d1196d05ae0c4816a88fb15348e3445f885611f200fc01f08bd178629985e08d1b1534346410b8daa042a08dc11b15511e7683c80b68e43062453e46f383c6400a33fc22710dd17960208a20821b078c086445f8026117a0cfc189033d17862958a2a8b7b0dac56b45078de622f20f0c1e11b3d0f2e18692a68793239c47081f311ad0e5e54888290f86097433e92a90549))) (q (q (ReplayFast.packedGroup 6 0x3605d831706460bb400682510022020427283f700ea2f1c01e897b02d22ae429187f504f6356c20f823f0bd206b45e44081801a0fdc1c7808101ea0c5c73e832300ea0044736800d0ac2094442a87d31c4216bc005826326c617e49c742638fc63f9c13190b31bb10e3e19180bc84c7015c2bb822f041d020605d8317064601d4008800d05da0d7c040826307e22b4c56a802f0aa20f4c3c086ed0b1239bc02b83dd23be174c28e8575262a49640b4426381760c5c1918075005e00442a883d30f021e8404084870dda003412882ed0d3a05a4291851d01ea477c747843918ce2ae413d8d5b083e10d42f48e8d1d2206b659891f681eb0fc40064083817a1202040c317064601d405d802f002215441e987870fde02040418acf030210ac18b800d07f23a742498e9a810302ec0178011001a162418b832300ea0bb41af808101070c5c008800d08560fe473840818aa2394c07a8b3507a61e2c38a901b0ef61a7486481690caa46d429186110f561ea43b688071546356c1438391076d00460068317064601d405d82ed17a60fdc7448011008631b432e81ad086e3aaa008c31705da02ec1918075001a39e45e9802f07ee3a241f88e9300ae094482e827b01063aac2ab83d30f161e0437683c10ac206b40b9865d0fa6388c0ec8081002203e4131408180ee02040598e9705ba484c2d341ad805e155c1e9878b0e2a406c13140838aae0f4c3c5877b0d3e06041dd400d862e0c8c05d82ed001a020c7578bd3094a3a2403a854b10221e043d0878b0e2a1e1c3f781ad04c7124c75341ad805e06b2041c00d094a0c5c1918263001a0e3c05d832105da10b45e88e87005e082c041843918d5020e03a869d0aa2010c0418089016605cc2498b1b1d4910b618b832304c600341c780bb06420bb4216897b0416010c5e3803d00ea1a742a8841f17920224059817309262c6c5e6442d862e0c8c03a8263001a0e3c05d832105da10b410585f70b56124c74145ab8b561a743098ac50afa31942d7853f1c4116ae143829b1c4214fc632442d817600bc18b832300ea098c34e855105da16aa131c00d071e0c5c1918075017639dc5e284a504c615c41f68e6e84c739b40178e790aa240741e9400d871e0c5c0068e791cea0fcc21a8e6c801b0c5c1918075001a1a7c34e8eaa801b0e3c176831701760c8c03a842d06420fcc006823fa3ae2f1a006c3f30a9600bc2e18eab1d12060421b841d02ba0f4c11f8e970a46394c3c087bf001a1d0c711800b04c5170e1f985c3084610d442a8e7f0f7e388400585f70b5e4d8c2be87e50a3a29fa2e1c5c307e63a122e1c02f0a9616ae2f683d30a3a4072216cea91d5e2f442a8802f09223a9424a84351d0d0e3e191831701760e3c03a842d0b5639c42178e748b570c8c18b80bb071e01d421685ab0b8612542a885d51d522f445258ea48bab0c8c18b80bb071e01d421685ab0b8612541f585510baa2f3c74e8e91005e08122eac317064601d405d838f085a15442178bcb14963a6a2e1ce85085e3a022d5c43508563a72216ceaf1cf22f4c7508eab0a9600bc2488ea7092a10a4744438f862e0e3c21684a51d1110b61c78317064601d42528e87106a39b21c7c317064601d405d8b4d007a0bb436787810f161e1c3d087150fde06b42498ea708563a6a0d6c0f926324dec80d8691098246e20a8c6150eba1a4c8ec86db0eae1b2432b8a5502761adc0e2835d02ae10b41e0856d17e606b40a8838f0e2e170c514456d8d6e29540e2875706ba055c364861501ee076c01e83c1035a0e3c2d7872b00a214842b6887080a3014403e86ea835b195c1df813b01ee076c01e83c10ede1dc43b68809035a1f5441280c30ada17ac2d585d486c7055c8e6872306c6206c9558051035920d67408bc7048e038c378482d82fa152c5c08cb5005e0fac1028ca2903f492c1ae480f8eae0d7236fc2470dbd1fae1258fda8fb703bc442874981c62aaa392c4630c0a455c49d400797a62fd45df861503fa18ec7f980068da71a6c369417f82fe06040be8cc082ff322c0bf8f2c8dfb2fc45e2869b0c2a1b4e005857c8ccb2d0c77e465d9cf205f463645c38ada474a2d9c1f3122d16567958fab0d3a3ea22c6c69b03f914d629a818102fe322229ad0751e55149630a90da8a431c9440788248a1f15442ab8f0689d7324c0be8f00891706040be8cc288fb05f401a80f70c2a0e148388120889b03dc01a817d156e1d24090442d8aae03dc30a925c882303cc01442bb97ee2f9c35b8bc482d31b4c351415d8a960aea05dc32102ba2e142088d35006605a46aa80bb1a9a0c8c0ac854b0c0a091c6a580e3148e3374125896a8823057419080bb1a9a2e140b48d550c0a091c6a580e3094a0c840ae8d27064605646a886b50d3e2314029898081770fcc2318411064205745c281691aaa349c18b8d05064605641af80bb04f607cc14f8cf1048e0e142168d450a0e257c332895b12b22352216ccf1070a05642a586150b6615c41f68d3a81770c840ae8b851a6a05a46aa80bb0496432c66e40bb88220c8c190815d02d2082c02190bb170a355405d8527089a33748c8842c889b432c69a442d9472151a208c323064205640ae81691aaa152c5c28c3b005a091c06d841104160fb469d80570b2a4b6437e85e90dda483c2404411801618140778d4b1142) (ReplayFast.packedGroup 6 0x3407b832305da0fe47ac9063083e03d47c141fb81ae010c04c80bb001a03dc19182ed10f607ec110cf67083e03d47c641fb8bee0004191809910f6035c29f804301c6000c05d800d01ee0c5c17682211c9239541f681fb0446111404142218bee091c43d80d70a7e010c07180f705da0e140a881fb07da3d64302841f1f06022405a81f30a0e25720fdcf43083e3dbc07ac08901e905462d783850bee091c00591c70fae1d0c13040998002038c18b83230ace0fdc1f9849507d63e7c3a48f950f963dd42a482470bee471c30783c70ae23fe43eb4051911a0b744ae400380a2000c19180991e6a3c242a980bb001a03dc19082ed085610e420f8f25191a3c740218089041603d605981731ca5026619180031e6a0144784842b07f23c92028c32300063cd41f580510a920fdc79940518646000c78980010646000c05d802f07ee0fcc79982051e49012e7ff800787f24612001c2ed017600340008003000e012c0e280950442014478283ed0cc901460018007012a0fe4110404b800e000c000800d01760bb478386b7012a3c1c21b82210782185407b81db02e602641b4804b0d22047a025cf2d005e0fb49d084fd1e223ca426080570f46405a003c003000e12941f98f2d08623c8a003c3f30aa2000c04a80bb000200bc006832105da001c25281830b1a3c7a003c4330007000405d8003000e012c1fb8f30809700bc2a583f307d63c8c1028f10800f000c5818b05001a185405d8001005e03dc1768f070a1e0f040038f310bda204435b8a55262a1b6c3c0814b028e1d5c1ae84f306c5001e0018f0719162c14000800d01760bb42c487d31c720f0430a802f01ee076c35b8a550d9e4c540b4814b0f021b6c3ab80510d920d740ab85208007000c1fc82ed0176003400080030a02012c1fb8006806b422c82340078006158412880f48007000c0b98007006a12941f5815103f632142178c8683f70c8c006861501760004017831705da05d450481fb1c66385c2d786d283f7154421782051e190546790842f1e5500d61f98007800605cc2a8800d0c2a000405d82ed038a32047828151008605d401a80071e022b7c04480b301ae20749cc8dea806b16bc01a41c5805e10d40258aff090a124c57d4151990205d471740078aa200bc280804b000e3c12025c5510c2a00bc0b486cf262a1a5c34987810ada1e0a003cefd040a3c02001c2ed064602ec0068001005e000c2d7804b02a2071400385510c2a0fac7828f010bea02ec000802f001a03dc17690db02420cd438787eb0fb237ac57c8db6838b154430a80f703b60fec25281fd02421a6c2ca870d038a47d4786415187ee05420e2c3c3078e3c3424d8f0a82a31584128804b000e03d6000832307e23c0407185f91dfa20dc6f5807d817a42ca025c3f907e6154400185af000e003430a80359e0a000400681db048e17dc1f685a11df9001e00686b70175000e00680bb0d6e154405d8001005e003407b82ed03fa048434d870d0eae0d741c18003000e00442528c86800f129471a4003990200447174001801a02ec191800118462fd40018007177e0e141ae875f0f121b3c2528c00800f00045fa80bb062e0c8c1908035000e146201ac17302fa05d45b84007894a000e0008bf50646308c00680bb062e0c841768c1b03021a7c28c85670006183c5b880810a9610c460f83f51825000e5fa83231846003405d831705da2efc00383850a96207c60f827b22a9000600680bb062e0c8c19082ed00022fdc30a85510006012c5f8869b10421fe43ab835d070600d40088bb70b5e1bf42fc85f717da0fd45f9403596c22e0401a81fc80971294001c32300022fdc2a8800d0c2a28f405d831706420bb41af8be705762abc3678a55023e1e043c587870f06071434b87570e2a1fbc36481510b12403a000c00d01760c84176804b000618542a8869d023e01f4000808116c5000634e85510c2a126c5c08b1d0c7602040fe87f916b62db4000842f08461bb45b48b6707ea0fa47ff8b6f241e2d9203ec2ed0176000c00686150d3a047c025807d02e606040ba80f509362c745de411f807a05a207ac17523d101f6001869d001a02ec17686b700fa03d408f8bb90b8e06b61c2881e823f010c19181dd0c1e021c29f801102ea07ec0ca80c915da07ba07ac00d062e2c745dc87bf106501f624a804a8007012c05d800d01ee0c8c176807d01ea047c2b3849b0c1e30745e0800b03021a841dc87750ef21d0c38982650006048208fc0431806047c0b98181183a10ac20f8c1518160224266840d08f602ca0bac043053e468208fcc030aa603dc1768e5280fb2dcc03e849b0872300a03ecb7308763072025c0bb001a03dc18b832305da1fd40258c1700fa2dcc01a817d089a04845e0870d0f42494c21c84c1180649fc2528c0b084a307203ec323149e294405d800d01ee0c5c176835f01ea0b343b087a723b601f45e0860f0f7e159c605841f180501f607b82cd0eb61d1c3af8713050e16bc7f28265023e04840ba807d038a210207ac00d06460e0c1c280111781012e00680bb05da154434e80810d3a154419183170fea003405d82ed163a18ec3fc88010eae1e843c4835d0d9e0e0c07a8b6316d62d6c25283f324a6012c26140f580222ee425283f3177a10bc5dd401186460042040c03502fa07f2008c2770c1d)) (q (ReplayFast.packedGroup 6 0x5cc3fc81750eae1e84721835d074e17dc2be85a91c7a037682280891476130480b8e4081a71a742a88615050e0e142d7835d0daa1d6c3f187f90e8e172431a82650b16003c2e740a18d3a0a1c0d640118142004205cc69d0aa206040fe40a18006012c028869d001a185405d82ed023d004604c800300960144037800d01760bb4008835d0eb61d1c34e800b103e05cc0ba8e450b5e0982008c09900de000c0068383070a004472240998006012c028869d0aa201bc006861501760004017832305da159c3078b1d03fa060404c84a51cb1026634e85510c761fec3ec84a507d617dc40a8e4a80a301bc025800301760004017800d064602642b3860f00a20e1472d854b092a02842488e5680a30264006804b000602ec000802f01ee0bb41ae875f0e2604840c08050814312941f983eb1f3208147bb40998096003405d809901420d743af87890d9d0286006804b0c2a000c05d82ed023e0eac35b40998176012c006806f01420d743ab875b0ea61d7c3898f65064621ec0218003000200bc07b832105da0264090807702e602e405980d701e2091c8de82c68143000c0068383070a004472340998c2a00bc07b870d0ff2048492d863b02e60d741d981750eb6391c3a3825e80df00340258615000602ec000802f01ee076c19182ed013221ec05080d302fa05747b2847d0242391c38686ed00de3d041e180570ae249dc7eb872b088a101403dcfff1e9901be05d800302fa000401782ed001a03dc090870f0dfe012c292833500f61fac7ab8dff01ba0154037407b8176000c0be804b000200bc00680f703b60bb423e85250242391c19a871123f21fac7a68dff078a01ec02a86f482bb034c0be80f71ca5034e30a802f01ee331464d815d1ca60f4c08f81790f021a64391880e8143000c025869d0646026443d800d01760bb405080810d3a185408f8c988143000c025869d0646026443d800d0c2a02ec17680a101a6047c58e8c5c81a71a7404040a18006012c34e8001001a02ec17680d302fa0a6c40f83830142150c0f9819481430264069800300961a7400680bb02fa29cc14d800101422c5412581958bee036c12384210446245438589448143000c025869d01a60a6c05092bb000105fe3f1936281430bb405d804b000600340be881f0706000401783210e821cfc38487590d920cd41bf81f304962464512911300ee036c05040d38006012c191809910f6003405d800106420bb41af869d0c2a00bc07b81db03fa0f2431d85ed1fc2051c3fc87fd14ca298c3ab87e70d920d741c483a701a632543d88c91078a16b49b1872b0be617342b7857324f5034e3d0861503b60f1c9bd91db098249fc64885ad26c61cac2f985cd0ae6141204cc04b000602ec000802f001a0c8417680990aa21a740fe8181094a0fcc41685348133012c00180bb000200bc00680f706460c8417684a5092a1ad40bf81a102421c343d080990d3e13a40fe84c10a96405c43340998176012c000802f00a312941f583f31f523e647bb854b0409012e00180bb000200bc00680f706460bb404c8051199205f4069804b032a129424a86b51f5a3e9c09084e90e1a13046b44195999205f40fd404b81a602ec001832301320144664817d0096397414282a71231012e19183f107ee0144025864c81a702641918051064206842528f690176000c664817d001a03dc17681950646014419081a1094a0fe496a4051813202ec00680f706460bb402883f301a60fe40fdcf69032b21ec72940f587f2082a069c099064601441f98f690006000400680bb05da05cc0c081751f5a39741c280f709263e9c30d82cd0ebe1e2440883f91f5d014619180991f4201447c780d3094a10547b440d380a20c8c04c8fa10006003418b832105da3eb42148fd11ed2183c24a8e5d070a1e92028c32301323e84001800d062e02243df8e5d070a034c7d684291ed20fdc3e4850700a1034e19180991f4200040718003001a0c5c3df8e5d070a0224021832127160e6c02882510ac20fc482e80d3016622340c88195045e387c859835b21124e24266877e81a70b74598904b26ee103a028c32301323e8400080e31f5e18148ab8247115e014c0284099862e034c128856101320b742d383f921661ae44234099864600340ed80bb01ee0004017809901a609441f880f502a30fdc05e40f587ee15841fc90b301ea08bc70a842b1c0103d6005889311120cf42fc81ff25aa14dc7ba80b300ee260a069c0990006000405d832306420d7c07a84a507e61ad430280d30b32014c9be81fb1f563e7c0c086a10e49034e0a88fab1f3e1a8406941518016091c2fb833d03e6228207ac0f50086026400580bb000200bc00680f706460bb443d81510442091c2fb877d148e088c0f9824b11424c9470442238842224a0a8c3230002026407a815101760c841af82dd00a624840fd8f67085603c47cf41fb805e091c2fb877d11b224744b9826d12fd05460218001062e0c8c3df853f053e001402982dd0dbd03d604c8003000202ec191832102a203d419183ed25a9054625283f30d6a122c0d0860501de221c2e087da81eb00bc07a84391ece2d0c7a140f5998e1df4653409980060004006832301c6036c04c80f5193a32ec2a983f9198e17dc32683ed194e054411193a718c103d60fd804301ae026400080e30176) (q (ReplayFast.packedGroup 6 0x266c44c910313310a160c48dee81474e640024059856e0a1402c8b5109f2028c546435b8a02474a19fc5010df50ade96b82850c92002c61082b700b24ab4085862d132e22644cc84771ff90ade15b913a864b096c6f88256856f0a1408940b988c602e2142c1a309f614dc96b8285056e441c2b2824b24060d1c0d043239f820c8c40142b7a56e062415b8ff710050a1696b86410c8e0c944018dd100024b5c19288030546191c320872705090cf651a88268677422c5a5433189021c1a193c1891fed0af68538b5082bf0aac15e40a387f2181a02cc4fb08d64b5c25792d70c7e13ec8a8929701ce028c05481d1217e4034193837b07020cc402c815f031244f43ca821921350cc627d93d2864f454494b92d7064e4b5c16e8645252e02b4861867f21d10c9e05690c323490c8e064806a8643002c4cb4317841a16f217fccb70bee32e2174c55d14ad0b6e2ab86a320461e0c28e8fee859b158c84342cb8a92001490442bb801608e40f642838bee0a0a083cc0711460924083911685430fe41fb933e85372f8c5ee843316bd023602b808c852303447ce428f83e60a8a142c1e106fd09de4d18c1a84cb0744586906b0a7a034a09ec1cd027a195437092dd229e44543e287c100ae20243cc813d0caa07348a783270dc2466450e8a6b222a184c2c8802f08064832131c9fb27060bfc88242618a72374a116c22d1751005e0c78b0d0326005a12fc2c9047f18b408880d283931984223418b89e20724548904d031508c61d4898f123108860ee8201053e00040ff80a503e6202c65484bd1bde43aa107cee71f36460c3338f9680470054011415d849607dc0fa815c841719043238544823303240c48118840b456c10984e7272d008e0119008803341bc00c41fd851e479c17841fb8b4a47020dac33f036a09620edd293170506562658121075902e63028340800b02e4002843905b5001600280b99732089c05c8243048e08bc6f381911bf902e65cc8227017209141188de717460646000907e81732e641138bff175e41fc11680011bcd0016148819100162e641138005048a08c46f38b590002010c54b834705b629d45ce85290bee107c21a862b0b5e4d8c5d388ab0d3a02e40448a3b175500160c88b9916de010c16d806f000906465cc822704863154123822f1bce010c6f980011c36082453a8a970a5214ac3158dd5163a376c2158e11000a10d482390451156115c948900d140e0ba2080c10100820c64099417f88be3e0420e8f9881a7034c198409d813a05fc68d40099b6e1f5c3a18fe7001102765bd8195199e349c2a9809d03b6349421c85f71856107c29f8d1f032200046028cdb049600d20c8cd27087230ac20f8d1f01124ec40c4809d032a333c6938439185610d4691841f1a3e10ac69080432176470c0c88d090a7e1bbc01ac3470a5200d20c8c043011202cc0c8853f03e64ec402e80292712133415a908b037a103c087853105a208920cac00b03b634940f2919b1a4e2ac45608194813b05fc68d80d71a4e07ec69285f716f6091c04e41fb82fe346c0edc6631a4d06b612690b2813b02740cac42b1a3a0fb4690417f87e6349c690842f0f9d05f6000876682f3185420882ca82cf032413382b115de02ac90c411984ce0ad415882150d9a04645a2839e82bb099c87d412184ce0e640dc8744823306241338273073e0a840b381f5005203c610a90ec81bb000449b40d380020cb2067c5dd0d81030e33381588177195c8a040b98fd21fbc3f1854b0c26138c2c78632813305341e540818002401203ec00b1b863e8460a8f9f1eea17dc2584051819e116a006c001070200347b28227049637fc60080550ae6014401791e3001a3d941258dff0ae6300402a822701ae036c0718c9b1eae37fc107873d0e8e01f429f8e4680fb002c12e88050566470c7a6406f81124ec2028cd35095e34d4029806b1802326c06d800d1eca092c6ff8055044e48ec3a092ba80230fb47a0400f80020e02006c00104a20e02001c0db01c632e2000c003001e0044000806f0019000600083f90021000600080570006003c00880bb005e0fdc7ab80e300a237fc32d91fc80a300442b08251064601f2025c3f9083500361f88f408007012c00180bb000200bc00682ed0aae497a007c00d0096185400180bb05da1a74037811f001a000c05d804b01321fe43ab835d070e1b241df88010e261bb4176801104a2158402885e9001e000401780f703b602041f883f90b4e42cc2b580b90bf2324c2758e051e7237ec213811907be0f0c19d814b01861e7a05cd0570bf238fa040c0990ff20bb405d800d0006012c00882510ac201442f4800f0002154401780b90c2a076c2e683c707e2020204cc2ed001a000c02585510d3a134a040c3c3078a020471d400f8aa20a1c1c285af06ba1d6c3a38265001e169c2b585ce80a3012c001800d05da014414385af0daa05fa028c2ed0176003402580030d3a1854037811f00a101be1fb801080a301bc02840819e7a3cdc3d88f3a80df00441f887d307f238c2028c2ed01760034001804b0d3a1544028808118b9014617680bb001a00040178003009602e4721869d0022094430a8ab904f6154431d857d0ff216a471e87a101b90046006804b0c2a000c05d8001005e0bb403780510aa21a7404c80b90022047c06981fd0c76) (ReplayFast.packedGroup 6 0x82400a907f200a06dc0ef90b3214e0fc413584a707f246140ed41efa00207ec0a9857f03de0184112834f1ada0be46be41fb8afe0184112834f05da400481e84af05dd07be0f2857f00c208941a7900103f6098c0f784ad1cc107ee2bf8061044a0d3c80084af02a60bf41878e5e83df15fc0308225069e4004040827b095e48d43e841af807e37b201dc03d0076442a0cec8b920a232ba05cc2a9010101c601d902d00e1021e219827880fb0114077406787ee181402283eb01de46aa022c4a50089016e0c48fc324fa3ef2022c3f707e618141f980670312016c1fb804526ea021c12d807c810f0fac2ef8089095a159c24a8579078e200c130407d80ce0114234827b26ea01641f583f30bbe016c25583f714b2224410783ab092a12b426c86cd0b6e01f2022c0b9033a011424a805b07ee296426a83eb07e6019c1f4805b09560fdc2568403075601640434045833a02e41f9806700b6011425583f707d612b42b38495068e135435a832d0de60d0420183ab075a17f434f879a833b02e403383eb092a13540ce8fb30681067602d83f704b612ac033853f092a12b41f984030d6a13a440191891dba07cc1d4886122b63f4c75c40b980ce016c02283f70d9a02e40ce825a8173019c366805b07ee011405c8a59033b12b429f871e817312b403383eb07e61b3422c83410956016c1fb84950806021c02c83db0755021e0c480451f7a23fc35a83aa80fb19cc9ba406780b612ac1fb83eb07e6166425684a5092a01dc3f6829500fa1d44201405b894a0fcc033805b07d6166424a807789b2135c366808926ee15e2033c3f300b60fac1fb84ab00a6064403384a5223e07443f6905100ee01f635a84e880ef0bb416e80d7072625c462481fa80cf016c25586b080b7011425583f707d606240338227094a01f42b383f304961254000853f1fc609ec35a808726ea48f40598fbd11fe014403b84e901723dc47be8e4f1f32016c7074087808a01f400084a50ace019c7f18323113901f6252806703120fdc0228257010e02cc05a8059095a01f4583880307e643dc374819d02ca0f520cec2a309560ab414c83af0b06197a03ec4ad092a011404380b307ee019c12b84a5031212ac1f583f3100601f40d7844f082501f69e9880300b205cc12b8227031206740f7816502c246149b580b90d7601f443083c90809104e1bd84130051021e04382a31531104e1a2877e875713841d58976882303447d4406783220f2c20884ab07d612b4252880303120dfc13e838100ce034c168911b010110460c883cb095a12949e944059b7a352408a8f90880735247738f91181e3e5c4408f9a87d312e42ed889087ab0fcc1f5849507aa21146e991c487bf0c3c188815887bb050422142e385ba0b8a1e5c0450b010f262ac85511b910f1e82284f7108a166c33943c59e461a6c78f405b8b5a016a1dfc00110610b6616c80d2871f23ac2e088ec857b23742e088d884ff30cc69784391a99066e27e91dd09b5054e0cd8d1102a60fcc68541539a2e0af431b8b791a2a054c3c187d90336344447b827e857b066c1fc8d1084ff0fb4686419b84fe342c231819a84ff10ac68b422980464ec20cdcd171a2210bc2528d1282a7154c1e9413f82ae04fa040c32102a611c4005893d0101054e040800b127a002c49f80e5026e0c840e6800b21ca164c50e8994826f002c47040e58016266a040c0e5010213e409b408181022d4400581531232266c4ce893f1132238436d806d08f2265c481899282a7002c872808116a211e4072819b0702054c49f419b96a202040b9800b21ca118c2f4819b1112251c4a4894311a213144a0419b81022d4409782ed01ca11e40b9800b21ca00140a9837f00020d140cd8229235a03447ff8b4b057a13dc4014229848e08ec5cd8b8b0a9203dc72983f31549054e52c83f302a6091c5cf83b304fe2d7a0a9cef7154e42e406841378e9a2d42072c3f90103002c040846516a2025e54f860481032d44815800b127e0e3c27c86d9077e0dfc19a838105da02041af8589001608a41a2899b133a214c44c899711c212fc036866d03562e546098bcb02a6185434d80e50076149404b8136877f0efc0058db9127d0efe1c7800b20ee2ae4872933e871f18145a841fb8bae46b20edc4131025066e5ba81da824b0d7c09281fb223a04940cd838f06be08f4843438fa1ee04920cdd17f025645f412a812586be0494013812b250104961af880b06c22b9410e8189024a0a8c1348b0d06520b4488d82a8824b08742ee818903fe05b48448161056a050409282d1071e066a095c18906be16941fb80270256202c1b08de9077e07fc2ee821d211205840b6814105a20e3c40182b487833e6434e8f9a877f16941af83611bd2202c09583f70706273c194412b8b4a0d84405812b1bd10ee635586ad00d1067e0e890d703121e540d0812d033d0ede25380bc87672f645f18b9f25950eb677682451f3d0eae276897487532734537429985460a6406943a780020dea1cdcaeb1b350e4669f866e871f24cc06943898c6235fa1c3c435085636f21c2c03125f90e0e057804c86d3305434d8c1286c705fc244435d929a24441d18956866f0c6c19b855d0aca0d4219bc31b0c463edc19b43519f6e3c0a1a4c34906a2094a04fcf931b823bac6a68f57013e304a15bc995132e))))) (q (q (q (ReplayFast.packedGroup 6 0x2baa1c2c9e101b60bfa168c2d1021d0e0e2e886e5157d0dc638382a486af093c1fc805310ba0fdc1ab84a706c50d5e1f883f90b4a21744ed86a686a745747fd915a869f139c8ad4343a28a11c41b8432d854e0fc4718415182a20ca62d2800f0b4a0e040c481ef054609ac32181fc864f002c4cc4323a2b609a41cd42e5a0c20b9217dc2dd11fa24ac08b89c084f309e4662426f8c2a0bec34e875c84c736f48868f5282b3098c0ac830b04dd0b4e16987cc84e309c456f8f1b082a3c1a18bc2fd00b225bc276896885fb25a4277891085f301141fd42f5848e08ec5cd42f396622982173c98705cd0bc64e191fb142d067e1e28f24832f064c0cb90d70312067c55a80a70bca446c097804110ee113a0cfc12f095e065c0c780ad033e101c0a1836685cf2db41738c1a85d7466485a851085d30ba473b831300e90ba617c887e851b0b7414642d980262a220bfc38b02fd03c600980f085a701843a542958a4e0a5215dc031057500fe01f8384803f007400f42bf8a82178215bc22701010a668c481630c4e0e620f1c1e305d503ae00080ea852f17748d842958a66464a046c239011909be17a830d199505660ac807505e6098a132d0a9266109860d881bd2019069e6e39168831713b44f2414f8f8a1f0c38c867d029e069c0c341238246062a10ac237171d01f61f9807c83ff166c9c84131a0a61812023c047026104b6023812d02630104154412d810207fc2d28047025a084c0ba8252825b002c04081ff0b4a08549568137025a24642478131008e04441bd81c3062e094a10ac1ff008228fa107c4af00a507fe09880471e5e02020fec59d10d500e64de89c50992246a01bc039007e00dc6494039807236820efc5610d65071620586d7081906fe8708ed083330c040e2408f8016266c047817501020dd400581df041a238434a8996811f002c4cb800b011e06fc0cc8918837f261443188e08333044c040837b04260acc054817515c206cc0dc81fd037e06620fec081064e2b820dfc53f107905d605492ad037e33340ba808f811e06ea0dfc00b01520c841af808106ea000409b81c3113202a400581bf06ae08348b486288387002c4c4417581520d7c190800b0c5e22640e782b6811f0204896817522d201641af80a9001633343148321011e24644ca88e1022e29aa0bacb1f010104e6538868e815304dc0fe808102264e5c106853b05ba002c7ee80a900a618b40728657234607ec81340a9815203bc8a88113010214ec00581371fba43ac137817523521a3a054c113010214ec00581371fba43ac23d8fff015203a45aa40a9822643ac040853b272e002c09b8fdd042a03240c48139145a02a40408175234902a60e184630102002c054879502c204149be84a704ca1d5446f41fd8016044c040853b131107ee370899883bf0204000883c837f06fc1ab41bb801626720dbd30d0b821afa0d6c0ad0551019e2318066831b34d414b8cd082db4104775414587ee36fa0a0c2d301a5047e189811e826b170423891870cce21b2075c21d02d90186183830502b101460dc88770b8a0b62014c1ad031a00a403090010afe04d41128141069e06dc075907f20a60142075c1bd00c206342bf8225028206b40148145200203ac84490a707ee099c13d8383037607ea075c1df036206f4030818d0afe08940a080eb028a4eea0dbc57f044a0cbc2b081ff2112169a09ac1ad00520184800824d042604d4485832e826b084c1268145200204d41068589138606dc0fe88e307ee0fe433a89b11afe360c214912283fb270c2d285890cae0d0c3b188070cae2a8c4e041b7828a270c10985a5026a08342c481b70cae0d0c3b1880703fa290c55189d083fb270c2c4885911d106de4d885a513661b842c488e3039a26bc2f78a1d2022015c85141ad87ee15740c690010052054c0a28061037a04d410681ad26a2079c48585a500762c940db90ef056a105c12e86d90c1a18b42c486430c7e270c33a8669100e1d8c3b583430f6a26cc4d5912106b6436c2f883f91cc906de03081ad055a06340f382a2835b06b42ae82130bba42ca0d6c1fd035a1b0c1a78141031a00a40309001036e077c107911b06520e74109855d031a09ec0a2900121661b9c0fd420f831a00a40309128835b15740a0818d037a06b43009089214e0054021826b153e2b720fec35300d215fc0ef82e9074215743429001037a0fbc253819c83f7132c8bd418d831a07be2d28080831b0fe40c681db8ac206b20c6c145001606344c2802920020cca0c6c00b07e2461435c90010aba19fc1fb86291b1d00a60309001005206f40d890a703860a82028c3f9267d00a602880290082011c05c4029a002018407e805107ee15fc112834f03be00a40c68561010209a41528089095232ba028c24d0b4a089c07e8061200206f40d881df07e20fdc1fc92310542002c0208029011201441a08d8e828b01840d881bd03b604141a7814483b7400415081db049a400417781db049a169480081ef01fa002c0fd83f907e21ae439482f083f7076c0db855d03de06f45928a450c3e14e4800824d01fa0504176820f03f632c482286af057e10641fc81fc841f15740de8b250a7215fc0ef90b683f70bb486f8a450996438a0f7c1db00c2084c0a241db8afe0184112834f200207ec3aa857f037a0bb40f790530ac2) (ReplayFast.packedGroup 6 0x2a443e387f30b820a2c2ff88f30b9643e2161c1a90b26118c0db82698b2606a4176846327a224044398875233e19b435f87c50aa220241c886510ca616fc39587f90c7506a611b822d047a284436e80a908c625a44948a0f0b2611ec4fb85d1035217042798a051b2a1fc43ff93d7145e27b211ec2dd0dd202a40f980c9047a014c00382a304ae0ab420b864b164908de16e8a0c845b1c2c05441fba18a11aa0c3c9911ded05e6029819082ef0bd48d6414983f6266a0a2c0d1222d04762a4851b0c31043e30282a902e1038642f83c0801317dc2a480088163089c00b80b103220fdc06cc0d90486091460840d997ba091c77440b1828a005a015cc5f048608b200bc02b07e218148de8f55002e324c0588f550a923d5a058c10f023a36840708ec701b202c208ec22725621cc43a982c701b62fea00bc0b1002e0a7c6d08f55237a043c1138f570a922fec0188c4e802f3d5405891bd021e005c7ab854901c20a8a087c96b048e2fea070c24b17f630146fd4017816246f47aa8ec7048a25ac00b80d983e63c0408789c0802f3d547638245237a368400b8d2f0a3e1cc43a982c4802f368476380d91b423d54763824500164b6c00b825b05fa4eea00bc72d0e860384058804700560bf40c480170165043e18383051eb212bc69740d986063c02015c0d9021e3d5c015825104963d548de8bfb1bc637ea015cbfb00563d5430283d480573ce402b80d9021e00041e182fd2076414c1448007002600ac6498d2f1eb2036c08e888b105e08bc6fd817703ce3a041d680f70ebe1be403c8e311c7d04760038f59051234bc1898f00821f036417e8ec7023a043c6498bfb0486036c447410f85fa01ac6978ec71e020c140058bfb021e0de208ec0d9230a3ce4058800b044e0fec1268dfb15d62fec944873d0e8e1d4c08e829f208e0e6208ecc9301b60b0a070c0b1001609a4044839881b304746d08f570aaa036476382271e722fec1fd82bb049e1cb495e8dfa81b336847ab8555023a089c1d58f3900163c0481c87330e621fbc3bb8753058a0b0c8de8bfb00ae2af41f380d901c2001c0a481871eb104761d58da11e72002c0bc8ec7046e2fec02b83fb1eae001c2aa8f590576047455e83e70e66036407081490fde1ddc0c3cd2f1b420c2c7ab809500162c3c780869d07760ed40ab8499067e3d4438e9379030d05e605883c51a5e011c5fd8f571e7236842aa82bb0e5e1f6447b8f55000e3d6411c872d1fce4a246fd875703120dfc1c08335068a08741768e81232e05e21e2cbfb1eae3ce46d0855505761cbc3ec88f71eaa001c7ac82390e5a3f9c9448dfb0eae0dfc1d6c335068a1b2474043aba30a0dc405842fd85fa089c1d58da101ae2fec1d680531eae001c2aa8f5505761cc43a989c8875b0bf45fd83ab1b42096c06b83c902390bf61d58da117f608e416e896b237a02c407780ad075636845fd823905fa3d4c1d68559094e3d621d6c3ab1b422fec06b811d823a015c1e243ab875602c407780ab17f60b741d68ec7077e3d541ead1bd048e25aa1d6c2dd048608844b5905323790eae05882dd03e60eac125824d1d8e46f48a243ab81623efc07740b181620eb2081c213255d02c604083ab049a36841278ec717f60f54054821307e2461408180070e0e02c4199908687ab0aec1e4c5551ead040e08982b5019a38fc1d5808117f60fc479c8057078602a41268da10062093c763872d0e661fbc0038f59026e043c09688bf01e6040c9558f511926140c78093791ea50f1e003833287570204113800b1bf60eb41d58da1000e418c5fd8055006225442bb83c587e23ce21d6c3ad1ead0eae84c8f57075a09341d5824d04a23b1c089939700d6043c09b43ad9eaa18140b843aba756106a1d0cc5b22e241ca1cec1810b6624321cdc39b086610c4779439b98fe10bc63d43939252045c4df438b9c52316421c8e2c8683096c04041698c2605a2194c68f01124cfa172cffd13350ace023850880ef01dc1ac426380020aa201dc03b19a1001e25382e507ee0fe415984970652205c374839d04f60e6c003834107260d8c29885391662486c1d0838b10920bb40f9865f04c60dd44668621013e10d4087400787e2001a1cdc2e5092e0ca41fb83f9102e0fc41cd439d87e20fdc1fc80b7073746141a0839a86530fdc1fc88170b4a0ca4040439b86c602241ce432987360fe41fb8125065218821cec5df0af10e6e17285dd1f7a48f41f883f707f24614593804305463ffc45883628567062415987f716210ace17283f707f2205c1f8918506820d8c8238fff0a1a016415980b703b64c9a1c9c341208e0d8a1acc7ed20a10b961fc80ef07e20fe48c284a707f20fdc1f882dd0d4e0d8c82884970b3201da09ccfcb1825043e5fd814d1a5d017e24b810e80533ffc24083928043168c1fc81390d6a008425480d28043158415485b122ee465c09c85370042158435890fd22f100862948561027200842af8029189a2d2402f868e80530d641b0802882731ad4010839b0abe15842958fd505ca0a8c8cb821d073a0d8409c439da672011c573439b8ac24a6a095c12b00510e669d28f4486d30da460741fd831207f218fc565063e0d1a1c9c34106c50e2e2408173016e16d42db879d03ea09ec7de85311ffe0d0481b838b044e363c8ad82751fa613bc131438b849e)) (q (ReplayFast.packedGroup 6 0x7fc207402b80720b7402f896b00ca36e406c81db0055019603282dd00be25ac01c807d002e011c11c800f1b7e334c48f8dc11662001c1c390451b8647dc26086cf1b761e043d0901680cb0b7402f896b007201f400b8033008e02b40558065048e08e4049829f242e41a41df8822812700e400b82dd1b7e247c6e08b31000e154c1c39045093e13040808dbb15b235cc07d908307a5019616e805f12d600e46dc80d9204200aa02fc07d00be011c01c8093000e02ac1078227014a0b7413d80650d0607cc6c788db043228d4195406580720b740324093841e00e416e934900cb12a48a2862080bf01f4049804700a600e41ab83fb0b321ae405280ab1342095c03280e70636017a073c357220d024e02380390b321ae403e80a5015a02ac16e932f0126001c1fd934904b60964032858503ee17142a2868b13b2451475c4093808e02b416e80931aba07cc8a282fb02a5024e073803900fa418c023822701d2029405582dd228a088404991ec81d300e400b80d722de3b52073c03900fa418c11380170066035c917807281271a0c197821906922b9a023c0ef00730fe404980e9008e00e436880a921f2039a074d2550151011e0549255008e024c02980f507e60b7407480fd02a603fc76681bf1d9e17dc4e040478072011c05481f70c4a070207fc10701ea0654049805301d203f40a98ec11d7e2f5c0cc8e5e81fb00e402380a903ea07dc04986cb0d8a014c0da80e9020e03d41f9813301fe03f451982e1099631c475f84391d6903a602980a901ea08148434093808e00e436886c5020e03d45264047807203d4192810701d203d401c80470c3a024c52c82dd12d618b4327846306c225b448e8fe9101a244425d896881d306b4054404787e615a407a82dd070219fc4a680f50152011c8c640e781ea041c26582dd0d620d840734093870241f419240398152495401c40918a6615fc94f40699222045c4a6403980d200e408380f507e61bdc23d80a90072384a034c03907e6204c01c80a9054e01a4049809081cf2ec40d4409188f6103a034c03901520fcc40985bb054d00e6091803900d202a405680f5020e132c0c480a50156039c00384a701220e041bd8ca918122632048c0a9015a03d408380e701d20acc1f9812109d24114657854708220c14122811905f6053413b406982460fcc03491e50c2d01a62538039824602a407380ad01ea03a415980a5020e0fcc16e80910072050c0828ef51d6e4e2c8e186e900d1041604e80a9015603d41f98155020a053457e8bf5083e47945f54155844e090c2fe903b0429041604e8189015203a4073810701ea0b7408c896105a60c3414f81051e6a4a446b782bd120e312a08cc0a9015a041c07a846305ba234c47488ed071e231c145811911c9050e27e90450c2d00e604880a901ce02b407a80e90566041c1f9846305ba11fc97f8039024302a405680f5020e28bc265403988fe1aa427e84e9208a144c65787c100c21ecc95c80388123062405480ad01ea0294055810706ce32a451980910996059c0904091815202ac0c480a501ea0d9c6548a3301ce02b407482b3020e0fcc0a184df09d212dc0b780910c2d050e05480e7015a03d407482b3013a02ac0c480a506ce32a451981550d520254083846305ba0bec0a192ff0a261f0c33e87970ffe131c49785c124561104796892307fa27720a1c39311f5048e05493270a7214a405480e701ea2c941a341078246050c19b80a901ea0dec1c081890a76084c0838d748287050c07a836103f61b4409183f308f6129c6fc8cae83f7048c0c481fb1e9e0ee20fdc0a90312050c07a83610346048c1f982dd0c8a3d3c17190f9035229641a388b8835325ac1ae83d8828702a40a1812304b6159431f81c08287001c091c0f5024602a41b0835f040a048c07a9086824711ec09180a901ea050c7ff86b5054613d4205840d0a52450a0a1c0f50d62048c05483f300fe0ecc1f98c770152068c07a85b11d6e43e4875835d053e08e41c441238246014c11383f301ae0fe41f6887b1d6e04f450180d70de2034209ecefb1da2107c77141239ffe1ad427a80a920a20a9a083c14307b9013655390e70bee2752023c3f3008e013207ac1230c92048c35a84a901ea0fcc0fd847b020e04f41538fff18ed04f609181a903f6080409e92e120aa43aa083c47b035207ec09e822107f20fcc11e8e130c9a041c333896c847b0fcc116ce13028907ee09e8080835307ec091413d87f204f40f980a8827b1e4409183f325ca048c32081c10151048e11e8122826b179c87c4123845a06a4091826908c625b44b78911047e04f446b919f0f821ecc27886a908f6258c2e883cd026a259c8799330827b25b446b884b109e118c06b813d12c908fe46b919f0f8a2024278880b12aa1da432b930b059208fc8a0426983520b74054812312d608b435481f308c628544958355072e27bc08c80a8824706a4054822d08c60b741348a1511fa24ac54887c50eca0b0c09189ef04ce048485282c9059e083451b89de8247048c4144285a1f2099c16b828504024a6a161c22705ba382a134c2690b1209142fb8187000205da134c2c304d2285a026c0ab00990b0e11686a9015206a42318b210b8211ec8c383cf0d7a172c83690f9268109a60d482dd25fe02a411684630b2609a416183731192) (q (ReplayFast.packedGroup 6 0xe485d8089016617dc2fe812512d60a3c8a24099810e00e429f4009810e00e4004853f176d00260588ba101322fd40738009007902c6000824b01ba05f454b8be701622eda04cc0e7013103d61f68be881d310e45fa40e787f2021a060c00701a5021e5fa80c117ea2fb4022808681832f9c2158bec81330264113819100022fd45f382b701622edc14f843916c102c65fa825d054e107c01a8bea813300f411d8b8e810f10cc5b0406380163f344cc40498ea200ae01580a8807b3cc40248f05004a10e401e8c88804b3cc45f980251b2e15540438f21011a018a012c0251e6612ac04c40258182027404c80b119123cc4012843b1e4e126c79540c1895a0262058c04501333cc4043cf2108563c12031c3eb1e1d0096031802517e5018e2a88f30804b03e40248f05010e0094031408780923c1421c8f3080c7026475e40259e623c140128f21033239dc0bd894b1be501267988045010e0fcc790403d80723cc421a8f2b01a20224589809d007a154c005809500c601247994063804a182c6cb4049893a3c9c07c83d30f161cdc03180590091018e0598bf300860aec6cb404982e6394c176921b00c500966448f31007214fc035809d008618b40688435011242ec79580b327164624012830d05d23af40bd8228804b00e404480b302e602742ab8189004a115c4418ca90d6e394c73b80f923e23c9a012c173013a00f482884c1099a039c7934015802a030430281511b71005600a80c101620f44302804921ee00942b0829f0262010c00080e901a6009c2bf85dd021a0ad445f8297037206f416840e98c0a0b740358024818301248a690f704f60b742ee80c1205628b4893804501d202cc9988043215d03a6060860502a201142ee8a2d024a1a3c54f8125081a13dc31040e181c2067a060c0250c0901260f78604804b16940128080806f23245718910804b0fdc1964015800e1812009c0e90026311c2ad83d1006e0094005801519424614024822703da1cd4381922116d10126040801301d20f441b8401580260fc407a4013802a2da40098cb7004a03a41e882270066153417f904918a6092c63c8817094e32ec02480fa80ab002c0814015802632dc080824716d1004e00980e900aa0efc00a83d12762106a009c0e900aa0a24619800719760efc009802502f6079c63483350c2a0c049244055800e32ec02a8c3318f203a45b482430182041202ac007197603a45b4803300aa4524642831d18d22ccc074826f197101560748c7916d200cc0128c530466015492380e9000e32ec5b480330d4503fe2548816804b009425480fe804b30cc01280ff81d20f4440b4025804a03fc0838c79029a2da2083c0e904a2092c5b48cb72196314a012c0ff01d22da40a68c7900020df419a84a71976041c634817b18a648a465b83f119421b3c3c08fe7045e0092083c0e919762da40a68c7901fe00041be8335007a080c364410587e2328207fc0ff000e03d2080c60505fe25aa07fccbb188e03a4642926926e503d607a8cb681fb01644e240fb996e03a401982db060e3212074cc93095a324c61984ab192632ec0748c4707ee0fac07e8cb301f60c4c64240fd892a324a07dccb7194215c45b48613110231e40be8cb905961f743f782af104232d2074cc9307ee079464980e9095a225a074ccb7192603a42568c3281d302c407487bb0e5e1f642a7858901f6328417f91c681f70fac64940f5821e32e2074c02f16d1039e07c92851ca503662b885731bed035e26784fc813f002c7f540938b4a096203bc42b265210a459d8dc910a2335a039c12d0679019613387011e91017e0fa81f704260c8a027c00704b500ae01c827b008e02b4052802b182616640278b95053e2fb45dd85af00be0194606807d002e19c409c938b073e112c3488073182a01dc25a8b7e80ef304c01e8d5b000e2782039c0390c262c745e59217023e2dfa032c05f007200ac023804f172a2fb460980ad00ca005c24d84a30942303c1b486b516fe05e460a839d060e2f72032c039092604e202fc02b0072013c5ca80470156089c0078bdd01b2088481d404f807200ac02380ad04f6013c02f8045002d017e01c8c1503ca182c8868b7f05da424c432404f808e00e40158045000e005c0848c10805701f4032802b093212a401c8599008e0d8c1f8803900ed00ae049806500be011c03e80a504f600ac0038039002e0b741f88b31009e08e46e0891f14760e1a027c03920c6005c06b8317009e01cc8fb891f11ea3932039c03901ae36f447a8f70809f1d3c51d8d488057019402f803900fa09ec0158db9000e00e400b809f0aa6035c039402b80ca001c01c80930312017c02385990d7200ac03e80170066035c1bf838105da0b446b7804f118237046e18dbb0b8205a2049c09300be00e403e801701ce3704254838681cf00e403e8227002e09ec916409380ca0d5c113805f007201f400b80d704f6024c831807387e203a4039814d19a623d469c40738072035c03992950e0a334c6e1878b0d9d024e0038065807201f400b802b00be36ac13d8dbf2459017e015804700be01940078039251a08841b040658072011c015805f00ca092c9468205059901964d0825880bf011c14f807d0156158402f8209049a429202fc04701560efc2b081dd0072029416e81f304421a3c59881d707e2) (ReplayFast.packedGroup 6 0x2dc4e080a908ea26fc4dc89c3016e270405488e7058206bc4a640b781ae03f405488e7137e02dc4e180d702e617a409284c51375035e4df89c30dc6246c47380a9012e06a44dc8015233e1f143e0819f0f5a1ecc036894d001616942ee89851516035c4e28b3907c226dc0dc86891ffe20ac152815d042606b20dcc483236a26ea0dbc0a9137a27044dc84dd0f321f0427f89be836b02249c440d7937e035c01581b501f5035e06781730196035c5938043137e118c0548c83138a44bc94d89b6835707d47dc80b2835302a423684770351067e054891b0e3606ac05480bf033d06ae48d81ab13821b9438d80a8836b2704054847711ce270c0d7c90906f606b622889ac835702a40d589c10dca11dc4739115015202fc4dc80fb1212421a0d4c9c1033f025c4dc419b840230fa0ccc4a5076d05262f4814881e3179c2cf40218aba008200dc01b05b1007600e80f0832b45848954035952e00d20c9c471036d062e238818a8323154476240a1862602820c7c44b046106265248080827725848b2812d05b228d209cc0850821037e00282a30552161c15580779906220c03b40bba33e1f1440487650dc60dac09d924d0176097c2fd409788f2025a028c2b10d0e06f4028406986c20e04080896b00fa06240c785f901be3ba403480590b8204e206fc00b07f20fdc06f90531b1d063e5f18ef701c60fe4775418980fa0d841c0896d020225ac07d85890bee4a345f183f300d2036c0c4805918fe362409c83470c5e159477d406992da1b841b0846300d225945358968831325ac2fb800b07020d849168ece800717a42e0802b0bfe000c2c482f88187030c0a9417d90160d84297826482331cec23981188257001c1fb80bd07ee009c0be80ff144604aa07fc3f701fd05f61fb80ff0b4a0fdc013859d008240ac36286c701ae0894516833c825701042bf85a50326063c0958a4108921dcc19e411d84822ac4899811c82f74ed448f403f85562c9201dc1af007e00ea0b7d21b208d03d601583fa810b36d42a380ed1e7a3dac20f8f7680ef0be423c83b702de021407a819b0055007e00f807680bf062402f4179803e16020b7c01f24dd00a600f802882d70624105416983120d4a0b3c01f0661058600f83ca80b7007c02d41558312446a067c01f019d053e00f88b0829b007c111414383120dda041c01f0105017600f805c8273007c3cd406b803e01aa085c01f021504d600f90188267007c82f4131803e29da08dc189023504a600f84668247007c8214121803e226208fc01f0971046600f85b8821f007c29f4107803e2142082c01f2759040600f86a481f7007c9dd40f5803e4dd2077c18902c103a600f925681cf007c95640dd803e3f6206bc01f1f79032e00f923c819306247a740b7803e473a05ac01f016902ce00f80b28163007c05b40ad803e074a055c01f115102a600f88a6814b007c452407d803e223a029c01f1159012600f88b6808f007c4594039803e22d2015c01f0901009645d801f807203bc00f81d1015a01f200fc025008e007c1ba835700a600ac01c82dd0b3201240528337213a2d1c50440a5804a012400f804706ea02941ab803908fe2822024c0a5046d011e02480a5003e00940298227008e00e416e837b074e0bb432586490c86062410381c11e2a26945368d990f1e3c1a052c02b05ba029423888fc814b029401582dd08e2284a052c01f004a014c316835706be00ac01c82dd015211c48c783d7014a24c2054c6e3039a007c01280530c5a011c04a835f09de144417587c5029e202408b866b004a00ac238801f05ba272c1ba8658814b1b8c1364025803e0e0401282850101009600f837f0162003c1c080a5008e00ac01280a902ee10ac0228aa48153007c1a280390d72062416e800705e6008405540258102007c1bf80b1043a062405280471ade02a406480090072091c01240c9803e003c1c08007025209f2058c0c90072166435c801f07020dfc0528047000a2bd431c83f725ea08a4054827081570b745988517042102a601582dd1185029616e896b005611c44b440998012091c01e401f803e02a203ec02b05ba002c14e836e803f011c00f829f2116012200fc0990162011c056801f005600e416e807d0d1e0a8c6318fff026a230a051c5610b4d026601c80ef014602947ff80990072011434740a58132007c02380ad005600e416e80450c4213f494880aa814700e40778045013200ac01c82dd014a4d2417c80a31f9a25aa051ca59053e028a052c2dd003e026437480cb0072188434784fd01ae102426880a503be4312055c8c318c5029605280ab007207cc99783770d7246141f28a9b2391032e01c80ad20cd026604c934900721ae404c85a3265e012401580dd08e2032c13a40dd8132168c02482dd11b6032e25e83f103fd026601582dd0fbd007e04c80b100560b7402487df25c200e4426801f0196062414a9349157607cc14785a31ade16ec84f820b067102c601582dd068502660158039013211ac27a806706524e243474099834600ac01c8067267e188434780ab09ea0d640e2927f07ca318c01582dd02d62d1a043c39b1dcd00260048be707e6021a004c00901d22d82004c0e7007a021c0048b8f17ea01145f3828301e900265fa800917d6021c20f83f317cd002604c800917ae010c073803d010e)))) (q (q (ReplayFast.packedGroup 6 0xfdc003836d07e200cc00f804b00b610a460d405b811a10a47bb404b980202347a0401f87ee044400f8da680670fdc01983f7000e0db421583f107ee10bc01acbfd011a3cf2019c42b085e368a016c015041a16240058137064e039c0a482131032070a013c2f700e9005601680810066009c00a804b07ee005630283f30c0a09ec0198027005a17a44518145048e053406d8015188a12c41f6809e802b0054016800e802b00cc01a8015004e2d5201ac033004e00b401a805b04920174409896d0cce129c326405d87e6005202dc035002a00cc013802d0bd2016c1fa82790486036c0a6405b804e0fe40a24035804e00cc00a83f31145005604b814f002900ce04b80331ffe0a9c013c02702a200d201bc42b1bd500d6019802d0c0a009c1bf800f07da011401a834b006e2a940bb843501bd00de3028097004e00b4007803306fe00d459b834b04f601141f685e9062e010415182ab027218141f68077004d00d6019827b004e00b4302838105da0dfc19a800f07da025c0228005166e4ba401b805d00b600d202ec02d062e0664208405b8bd21ce470384b11acd00de97485e901a200d439c80370b2e471c06c841f1c0500de3f0873703d6358420f8d5e806b17a45d287e10e6e07ac41d8b90806700b40404027808a009c019857f0b120834641802d001602042ee8007145a00d414b826b04ce0a7c02d880b016e0fe40fe917b002a40ac0958a83018e0bc407186d91032029201ac033006a00b41fc8119002900d60228027005a087401985dd145a02dc04b83f9002a288c01b80350472047a01bc04315ce414a01acd7f08563622019c097005a18142318045004e0834019880b006a02dc016808114b2061c123829f01a20a5c2989046806b25b446b896925c62552019c605005a177451690cd0102470402280271906087c10e8073006e0174893803314b20a8c9988fff015e05546578a0702bd00ce0a980b7004e08742ee8a2d2382320c0168043104e2b9c18f8035027a0c4c4a680330d3a061a02ec02d043a177451691c100ba010c57380351d6d017600582b8806f00b42ee8a2d23820114013821d00e64774302846319060254092805d0e760d8401b817d14b214b4590911112ad01762ee8a2d0086023a02dc13b05dd00ce47680ab00da254a016c033005a01ac9968041832e01040358178805b00cc0228033190616948ee85dd0c06025c0428093265a010c0508493005a13f406e805a805b00b4042932d0066177414685a50c06025c04980a1094e1a3402e849302e6049427b8155016e054c82880f3005e3adc09e83131ca63b3c0c88ec8814300cc14681f30086043c106810b0db243dc64185a52382477423180a1024a029c8c48ef5033a29bc65888450a2a055483e81e30f8a241c1ca82d310b502860218227035603740c78616810b00cc2d290f707da025c2ee8603001600b411385e9017a066424b80cf0162035c000828f1ffe02142a386170302028206bc0330162320c2d291dd005a089c2f4816f09aa185c27484cb03560212067c0330b4a47740b9880313ea414406780a18a8e002c01682270bd200040508db5021203b47a040cf95c20dea050c02d0a92151c00582270bd20bb40008db5010a042408a84231e8d023e09280b28067028401990f708c6023c2d2824b201600049c981f7037a046c07d80bc806702840ca8033059a45fa019c0b701f6089c2f48c77012e3ffc1c580331d9e0a0463940338b4a43dc05b802d044e17a431e803307da033c5568c74819f00cc2d2863d005a089c2f4843901b64b6476c40a1a65a43dc23182a9011d027e64f8c8f083e329203cc99d0c5e0b92016d0f707e601e42d290f704f600b411380cf1eca035c1f680a1013e043c9168dcc813f089c151824b013d035e2d28079012e08b2067c5a500f2025c0688fff054e028604b8fff00f244b40169047051e486c05e40798b4a1814231808f005b16941138097019e03447ff80a1012a10ec08180d7087602545f08e2b154e3bc4777802d01b6076403c84b3062a260c07c815281af2a9c24d8ef08143025c2d280cf01a23ffc06b932d03e607d40fb80fd02e6068c0818be118fa38ac035904702a600f490d802f1df206440508eef021a399a081c12501fb025c2d280cf01a23ffc06b932d03ea0a9c06ec0890165033e06b932d03e643dc2d28ef7225a037466280cf007a049430181ab0995037606b85a5183e3bdc99681f301b6037206bc0d701f70fcc87b40d781ae16940058aa70206009a06bc28d2659027e0688f7b1cb63e2c04f8e1a816f02dc5ee80a907e62f6205bc0a917b2118c022829a81532f8c054843517bd02a605b80a9020e2d0205bc3d121cd02a61e890e707a202dc06b80a9086a2f7c0878009176a0a1c2d786370aa60f4c3c287e726c6129c5f240d797b210e45af841f00de2f6a05bc00b02a62e345ec887d001102a62f485f703b62f82001c0fb09be02a407e891b038e035c22280b71382174423780bf036e13d44df89c50dca144c50c871b0f8e0f5c3f9800281f703f448d80a901ae111405b81b7138211bc4df802b09de002c7cc83a1130a17041fe80fb0bee271415f829100fe050a07ec9c301fa035c22280b709ee06da07ec0a9016e270406b846f11ce26fc8cf87c50f5a0e0c1fe8445036e05940dc84d681af) (ReplayFast.packedGroup 6 0x96c18d856904ae0c648cb801d055a00fc1d7803980921ad404684f527122a1a01bd10d029e005a019c033000500d60058007006748b40194023800e008a015c00703ca00aa017c003005e054c18781e5057100ce0f282d4805f0c0c052402b80020cca011c001013d007e000815280330d3c0b440158af609840484001802a000400f80250681005600a800f0002007c12d401580020104154400180320004011802b002a0202015c0010d06003a011c019004607cc0074023841a00640888081049a042c09b8255038616f40724019895212b40358023003222e40478360804700ac0014019800600ac25484ad00d6204c24c812d005e049c1c0824b003245a401180c4805f12a4256806b102e04b41df8003095e00bc0418813102e115406a916921de092c77082e70cee091c1d84015803e0962002c00504b20052017c4af0d6900860f9800280270004001400f80a600840078013007223ec53c89fe8027014c08580210026003c026859306e60b0450e8046804300dc02580350086004c007805b006601b48b9802e8027004c03280348027019423a8038801f25a418b801312220164007805100c201a2007c07d00ee01441fe83a112c625bc01090730f861e5c23b90e900a61704220843d1aa2353404a84531a761e3430482a900de003c6aa84a701850146028896700ee01f483987c10f321374847896280a325bc02880618026244404b90e9145e04bc8674051804201dc03e8477211e17040288d4c8043235c029806100ee01f483987c50f5a00848df896480c3004c02c891080430f5c01081110026244403b807d20e61f0c3cb847712de17047d983fd088202541c691368043004c488807700fa41cc3e0879908ee073c87480530dc2258c2e883a107fa13744b38a2f0d02255c4b7835b0cf217040e49186802702a44ab8157012e0e8c1de817300ee01f483987c30cfa1f0423b81cf21d209ec02986e10246026c010896300a202fc2e883a11432004c38d833f001a0ff40b08057028e01c40bd40218152255c0ab807700fa41cc3e1867d013604440b981230156259c04b835d26621e5c3e287ad08ee014c03083fd081210fc1e8802112aa02ec46b402181aa43a403f80b10bc6315c0cd802122d102c603f80d521d2114c1fc819b18ae087c390407f8c820502030c5e701aa43a403f845d1f6603c403083d707c6066c1a6816b0282315a055c0a912ae055c04b817306ba4cc403b807d20e61f0c33e87c10f661e6487490f507fa007426e809b12c6044406a85e708ba03c40d3916900c2066c0758fc703c102a687480ab0039025e874807700fa073c00e80ab12ae025c874801d015202ae13390e8812f016404b896e8153255c03b807d0dca04fc488408d87da13d4046402d805a0fe4005808104b2083410980750117039409b83210526070a016c02d0016022c040824d01524abc610887903f208d2054c0ab0161022e005807501164394946408b8116002c05440b181624cfa055c00b00ea0fdc02283f3132e048423b838481534a3403a402d8102096c0168252814f0b4c05040a586120272051c32f02b2000a050c0d30005027e4b083330005025e33c818a8127099c00ec01d054d023e02f82cc811b44dc028408b8016308412a92ae8113089c916401f87f2007a015c4af005501a693f833a802b00540344085802a028a031c01500c501de00a896a805300540144075802a2662039c01502cd01be00a81da80cb00540994061802a04c202ec01503ad016e00a927480a70054082404d802a0402025c01511f1012600a86e8808700540244037802a284a01ac015141900ce00a88fc805f0054500402b804a0054176800b010204d4015936716121182015c015001604d404082ed005e00ac1fc8a9d18423862017d1a508c100ae00a800b026a044c015810f01d2010c45f402b802a21ec0408227064e002c0178171006600ac1f6808b0bb201840548c7f01b60132019c2ed0952308445c402f85da45f4553402ba5aa09fc186933e804b00540ba401d8546003600680590196003414f8043117e03242d8400d802a011402581f3008601ac00e809d004a118c006834318c500361df824b007a3ed4004800d006e00bc0718549148d009602581f7053e010c01282df00bd00961d38015004a0074022804b03e600ac01a85c111e200ca01ad0871d7d00ae00a8025003a011402581f3008600d447885c11e460a7c8458050804b0074022804b03e6010c015802506ca00d675b8ef509ee0372015c04b006a092c0154035803a011402581f306ca00ce0da8eb680570074022804b03e6009403783651d6d00968d9804a801b00348658df4803b005401a80a7009607cc14f80430066422c00e8adb01de29bc353802b00b60ea40128053000500964fe8015142a009450583ff0741016e27b848d2389014e00a90c109da0e942e089e900a63e641d084f707fe27aa019c035009607dc14f8163006500d602180b304e600d2025c045053e012c1a390530a4e422c028867a8097005414f908b008601ac0254051802a00aa025c20100a2457c84a80f4806b00540948227031d00ce14c80652262085c62b401f803e01ac07f401f81fe0fdc003836d07e2007c2548de51b6a0d8c0bf8035085e012a00fc12d07ee007c254836301120a8c05a401f8952)) (q (ReplayFast.packedGroup 5 0x3a002c01d0026009c008800d0126001415582ad005200ac05384a7117100ae026803b015a068c024402987e600aa013c011004300840074017809e0072009c0010026072c00b800d22b20074013890900e5009e252806709560fcc0d081830d6a0384497401780a2004e00080130062005c017801d006e003a00bc0130062005c029801d232e0284007802704ae00a401c803e8053028400e81b1036602b444180af00ae012c01487b70812086a01fc027007e0ab415581a4807f004c94d4037807e095a00bc04500a5004605b8011002e1ef412d8036805700ac252933e8007011c001401585da0052002c2ed00090026004817a80af452c001405384c6000a028c2ed220d013e0758002809b0bb4625404b93ce000a021c2ed184101061768360807b0954001403b85da142a01ac879000500ce421800280634b44001402f8c86000a013c3750005005e0048d8680233624004c00f000200440f28009009e028a008c027007a009c00480110082034c0038033005e3004018822705da002c0f487310ea6005c7b28e891a6a03dc39a81d5004a0a3c1f68f410786015c0ad86f9088a100403d4011805e00cc600802705da079464d80db0022001c127836d045637fa008c033005e300464d80db0062089c01382ed001607a439887531eca005c3dc8010806700040218033044e009c0f2802f0076155401a800717fe17dc6274043804e00f617682270f1d00ce0058089006500d600480d28067009c00480c10066009c017800901a600d401e84a71ebd00f6013802f00123a1c01e822705da15540c087ae802f00bc1138017237a038c1634035804e002406984a7005e089c01382ed03ca00ec97d872f0fb21cc43a980350086002c47b804b07da3cf2025c5f70d420472021c8f7150100d60178227002e038c4e44033805e079404e818d004e0024069862d0aaa0d7c0038d33030a34ac11382ed00764bec39887531392038c1f68016805f000402281e507ee095c106800b004e0dd41af800901a63ec43168075029204dc07292070385009e001800903ca00bc013800700021aea013c00903ca1e4c01e84af004d00be0f285891e5d009e0048311004d00260048045005e079405c402f8012011400483f703ca096c15480248057021c1cd816c801300bc015800903ca001c1a84009805600cc001800107be08e40044033800200cc0158035000500ce0158003006600040f283df013200f49e680378bee01da019c02b0016089c0008032805f0794011802b00160004017402b801e0bb4005802b0086093c8b483f9006d00ae0158042808f00041e34043801e079412d802503ca) (q (ReplayFast.packedGroup 3 0x9641098007003e045c48c8059016e052c19080e500c601e2003c001202500160008025000200142c4800b00ea001c07280030376064c19040078002002c95780550312006c01a80cd0066094a002c00104b208340058075007a022a001c00100b200b2000c001000a001c0028009002615840068003014e005400882a0802b0014004805d010a024c00a4013800a00240114003804200140048002802300641664009801e001412883f9049e0aa400283f7264e45a48238008800b00141af8011002601041098fd2802700141af80110026005c166401384b6003a002c0010009004612c800e800b004c008800500be) (ReplayFast.packedGroup 1 0x78001004a00040038589026e002c00283f107f2000c02180e5230a06ec190862f03e219b2003c001004a000409b800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32645 : (runProg 6 (evenMask 217) (s32645,get4 s32645 0) p32645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h87 h88 h94 h96 h100 h102 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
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
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s32645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R (R (R Z5740 u32 32) u96 96) u107 107),Z908,Z908⟩,⟨(R u38 Z1875 38),(R (R Z6846 u68 68) u118 118),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2902,Z7361,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1079 24),Z6132,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6982 u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3153 127),Z7590,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1298,(R Z6520 u94 94),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7103,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,(R Z7690 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z690,Z5311,Z690,Z690⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z6744 u68 68),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2633 113),Z7230,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7801 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z962 87),(R Z5865 u112 112),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u38 Z1931 38),(R Z6882 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2946 113),Z7413,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,Z4796,Z268,Z268⟩,⟨(R (R Z1123 u88 88) u94 94),Z6208,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u106 Z2170 106),Z7002,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3197,(R Z7616 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5116 u32 32) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1328,Z6572,Z1328,Z1328⟩,⟨(R u49 Z2517 49),(R Z7121 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3456,(R Z7715 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z722 u94 94),Z5394,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1499 u95 95),(R (R Z6768 u68 68) u94 94),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u100 Z2685 100),Z7250,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3697,(R Z7832 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z5992 u68 68),Z986,Z986⟩,⟨(R u38 Z1948 38),(R Z6906 u94 94),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2998,Z7447,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z315 15),(R Z4898 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1201 24),Z6280,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2295,(R Z7032 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7642 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5202 u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,Z6652,Z1364,Z1364⟩,⟨(R u113 Z2538 113),Z7148,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z7739 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5539 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6792 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2767 38),(R Z7276 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4524 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1045 u23 23),(R Z6060 u94 94),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2029,Z6945,Z2029,Z2029⟩,⟨Z3073,Z7568,Z3073,Z3073⟩⟩,⟨⟨(R u24 Z370 24),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1280,Z6436,Z1280,Z1280⟩,⟨(R u38 Z2350 38),(R Z7071 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3269 63),(R Z7665 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5257,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1396,(R (R Z6720 u68 68) u94 94),Z1396,Z1396⟩,⟨(R u113 Z2571 113),Z7180,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3561,(R Z7764 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1789 u36 36),(R Z6826 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7332 u94 94),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R (R (R Z5745 u32 32) u96 96) u124 124),Z914,Z914⟩,⟨Z1911,(R (R Z6861 u68 68) u118 118),Z1911,Z1911⟩,⟨(R Z2910 u88 88),Z7369,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4768,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1086,Z6148,Z1086,Z1086⟩,⟨(R Z2108 u42 42),(R Z6989 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7595 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5053 u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1302,(R Z6532 u94 94),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7107 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R Z7696 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z694,(R (R Z5341 u32 32) u96 96),Z694,Z694⟩,⟨Z1454,(R Z6748 u68 68),Z1454,Z1454⟩,⟨Z2647,(R Z7236 u118 118),Z2647,Z2647⟩,⟨Z3639,(R Z7813 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z971 24),(R Z5872 u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1935 38),Z6888,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2958 113),Z7424,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,Z4825,Z284,Z284⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z6227 u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7009,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3203,Z7627,Z3203,Z3203⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1335 u94 94),(R Z6596 u118 118),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2526 113),(R Z7127 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R (R Z7721 u94 94) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),Z5416,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1509,(R Z6772 u68 68),Z1509,Z1509⟩,⟨Z2700,Z7256,Z2700,Z2700⟩,⟨Z3716,(R Z7849 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4148 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R Z6008 u68 68),Z990,Z990⟩,⟨Z1989,Z6913,Z1989,Z1989⟩,⟨(R u106 Z3010 106),Z7452,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1235,(R Z6308 u94 94),Z1235,Z1235⟩,⟨Z2318,(R Z7036 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z573,Z5207,Z573,Z573⟩,⟨Z1371,Z6692,Z1371,Z1371⟩,⟨(R u49 Z2542 49),Z7154,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,Z7744,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z762 15),Z5563,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6810 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2775,(R Z7288 u118 118),Z2775,Z2775⟩,Z3762⟩⟩,⟨⟨⟨Z149,(R (R (R Z4540 u32 32) u96 96) u112 112),Z149,Z149⟩,⟨(R u87 Z1052 87),Z6068,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z2034 38),Z6964,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3093,(R Z7576 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z394,(R (R Z4975 u76 76) u112 112),Z394,Z394⟩,⟨Z1286,Z6456,Z1286,Z1286⟩,⟨(R u38 Z2357 38),Z7075,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7670,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1403,(R Z6724 u68 68),Z1403,Z1403⟩,⟨(R Z2593 u118 118),(R Z7191 u94 94),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3579,(R Z7768 u118 118),Z3579,Z3579⟩⟩,⟨⟨Z885,(R (R Z5655 u32 32) u96 96),Z885,Z885⟩,⟨(R u100 Z1845 100),(R (R Z6830 u68 68) u94 94),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2859,(R Z7341 u118 118),Z2859,Z2859⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z5749 u32 32) u96 96) u112 112),Z941,Z941⟩,⟨(R Z1922 u102 102),(R Z6866 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2917 49),Z7380,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4780 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1090 24),Z6172,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2135 u107 107),Z6993,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3177,Z7601,Z3177,Z3177⟩⟩,⟨⟨Z459,(R (R Z5062 u32 32) u96 96),Z459,Z459⟩,⟨Z1306,Z6544,Z1306,Z1306⟩,⟨(R Z2477 u44 44),Z7111,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3417,(R (R Z7703 u94 94) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z706,Z5360,Z706,Z706⟩,⟨Z1473,(R Z6754 u68 68),Z1473,Z1473⟩,⟨Z2658,(R Z7240 u94 94),Z2658,Z2658⟩,⟨Z3649,Z7819,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4005 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z977 24),(R Z5956 u68 68),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1939 38),Z6893,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2980,(R Z7436 u94 94),Z2980,Z2980⟩⟩,⟨⟨Z294,(R (R Z4851 u32 32) u96 96),Z294,Z294⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6244,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u106 Z2179 106),Z7015,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3226 u94 94),Z7631,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u106 Z505 106),(R Z5180 u107 107),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1339 u94 94),Z6616,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2530 113),Z7133,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R (R Z7730 u94 94) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R Z5517 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,(R (R Z6777 u68 68) u118 118),Z1519,Z1519⟩,⟨(R u49 Z2717 49),(R Z7263 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4212 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1011,(R Z6027 u68 68),Z1011,Z1011⟩,⟨Z2002,Z6922,Z2002,Z2002⟩,⟨(R u63 Z3019 63),Z7471,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4921 u76 76),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1264,Z6348,Z1264,Z1264⟩,⟨Z2330,Z7043,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z7651,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z590 u44 44),Z5232,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1382,(R Z6703 u118 118),Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R Z7168 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3546,Z7748,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z786 79),(R Z5581 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z6815 u68 68),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z7292 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4548 u32 32) u96 96) u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1059,Z6092,Z1059,Z1059⟩,⟨(R u38 Z2044 38),(R Z6971 u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3097 u44 44),(R Z7581 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4988 u76 76),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1290,(R Z6488 u118 118),Z1290,Z1290⟩,⟨Z2364,(R Z7080 u118 118),Z2364,Z2364⟩,⟨Z3320,Z7682,Z3320,Z3320⟩⟩,⟨⟨Z669,Z5289,Z669,Z669⟩,⟨Z1410,(R (R Z6729 u68 68) u118 118),Z1410,Z1410⟩,⟨(R u49 Z2597 49),Z7218,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7778,Z3595,Z3595⟩⟩,⟨⟨Z889,(R (R (R Z5661 u32 32) u96 96) u124 124),Z889,Z889⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6835 u68 68) u94 94),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u24 Z2869 24),(R Z7349 u94 94),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R Z5828 u112 112),Z951,Z951⟩,⟨(R u38 Z1927 38),(R Z6878 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2930 49),(R Z7393 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4788 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1095,(R Z6192 u94 94),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6998,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3190,Z7611,Z3190,Z3190⟩⟩,⟨⟨Z480,(R (R Z5077 u32 32) u96 96),Z480,Z480⟩,⟨Z1317,Z6559,Z1317,Z1317⟩,⟨(R u49 Z2511 49),Z7117,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R Z7709 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5370 u32 32) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6761 u68 68),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2671 u36 36),(R (R Z7246 u94 94) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3680,(R Z7828 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4017,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z982 24),(R Z5980 u68 68),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1943 38),Z6898,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2989 u42 42),(R (R Z7442 u94 94) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4857 u32 32) u96 96) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6260,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2203,(R Z7020 u118 118),Z2203,Z2203⟩,⟨(R u63 Z3233 63),(R Z7636 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5189 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1345,Z6632,Z1345,Z1345⟩,⟨(R u113 Z2534 113),Z7138,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7734,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5534 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1525,(R Z6783 u68 68),Z1525,Z1525⟩,⟨(R u113 Z2744 113),(R Z7270 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4380 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z6040,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2024,Z6934,Z2024,Z2024⟩,⟨(R u63 Z3037 63),Z7483,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4934 u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1271,Z6412,Z1271,Z1271⟩,⟨Z2344,Z7052,Z2344,Z2344⟩,⟨Z3264,(R Z7658 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),(R Z5252 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1390 u95 95),(R Z6715 u68 68),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2550 49),(R Z7172 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3555,Z7753,Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5600 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1782,(R Z6819 u68 68),Z1782,Z1782⟩,⟨(R u127 Z2837 127),Z7322,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4634 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1074,Z6108,Z1074,Z1074⟩,⟨(R u100 Z2062 100),Z6975,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3128 63),(R (R Z7586 u94 94) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1294,(R Z6504 u94 94),Z1294,Z1294⟩,⟨Z2384,Z7097,Z2384,Z2384⟩,⟨Z3325,Z7686,Z3325,Z3325⟩⟩,⟨⟨Z683,(R Z5307 u112 112),Z683,Z683⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6736 u68 68),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u113 Z2621 113),(R Z7225 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3603,Z7793,Z3603,Z3603⟩⟩,⟨⟨Z904,(R (R Z5729 u32 32) u96 96),Z904,Z904⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6840 u68 68),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u24 Z2875 24),Z7354,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R (R (R Z5742 u32 32) u96 96) u107 107),Z911,Z911⟩,⟨Z1885,(R Z6847 u68 68),Z1885,Z1885⟩,⟨(R (R Z2907 u88 88) u118 118),Z7362,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4757 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1080 24),Z6136,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2083,(R Z6984 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3154 127),Z7591,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5047 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1299,(R (R Z6525 u94 94) u118 118),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7104,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7693 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z691,Z5327,Z691,Z691⟩,⟨Z1447,(R Z6745 u68 68),Z1447,Z1447⟩,⟨(R u113 Z2635 113),Z7231,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3633,Z7802,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,Z5867,Z963,Z963⟩,⟨(R u38 Z1932 38),(R (R Z6883 u68 68) u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2947 113),(R Z7421 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,(R Z4797 u124 124),Z275,Z275⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z6212,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u106 Z2171 106),Z7005,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3198,Z7617,Z3198,Z3198⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z5127 u32 32) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1329,Z6576,Z1329,Z1329⟩,⟨(R u49 Z2518 49),(R Z7124 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R (R Z7716 u94 94) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z723 u94 94),(R Z5412 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1506,(R Z6769 u68 68),Z1506,Z1506⟩,⟨(R u100 Z2689 100),Z7253,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3703,Z7837,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z987 24),(R Z5996 u68 68),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1950 38),Z6907,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u106 Z3001 106),Z7449,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4900 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),Z6284,(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2300,Z7033,Z2300,Z2300⟩,⟨(R u127 Z3248 127),Z7643,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5204 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1366,Z6660,Z1366,Z1366⟩,⟨(R u113 Z2539 113),Z7149,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3517,Z7740,Z3517,Z3517⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5540 u32 32) u96 96) u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6806 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,Z7277,Z2768,Z2768⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4532 u32 32) u96 96) u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u23 23),Z6061,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2030,(R Z6960 u94 94),Z2030,Z2030⟩,⟨Z3075,Z7570,Z3075,Z3075⟩⟩,⟨⟨(R u24 Z372 24),(R Z4966 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1282,(R Z6444 u118 118),Z1282,Z1282⟩,⟨Z2351,Z7072,Z2351,Z2351⟩,⟨(R u63 Z3270 63),Z7666,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5260 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1397,(R Z6721 u68 68),Z1397,Z1397⟩,⟨(R u113 Z2575 113),Z7181,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,Z7765,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5607 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1797 100),(R (R Z6827 u68 68) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2849 127),Z7333,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z915,(R (R Z5746 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1918 u102 102),(R Z6862 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7370,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4770,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),Z6156,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u106 Z2115 106),(R (R Z6990 u94 94) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3165 127),Z7596,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5054 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1303,Z6536,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7108,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z7699 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z695,(R Z5346 u107 107),Z695,Z695⟩,⟨Z1464,(R Z6751 u68 68),Z1464,Z1464⟩,⟨Z2652,Z7237,Z2652,Z2652⟩,⟨Z3641,(R Z7815 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z973,Z5886,Z973,Z973⟩,⟨(R u38 Z1936 38),(R Z6890 u94 94),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2961,Z7431,Z2961,Z2961⟩⟩,⟨⟨Z285,(R (R Z4827 u32 32) u96 96),Z285,Z285⟩,⟨(R u87 Z1167 87),(R Z6228 u118 118),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7012,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3209,(R Z7628 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z502,(R (R Z5145 u32 32) u96 96),Z502,Z502⟩,⟨(R Z1336 u94 94),Z6600,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2527 113),Z7128,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7727 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),Z5509,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1510,(R Z6773 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2701 49),Z7257,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3718,Z7850,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4209 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,(R Z6016 u68 68),Z998,Z998⟩,⟨Z1990,Z6914,Z1990,Z1990⟩,⟨(R u106 Z3011 106),Z7457,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4916 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1259,Z6316,Z1259,Z1259⟩,⟨Z2319,Z7040,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7648,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,Z5222,Z576,Z576⟩,⟨Z1375,(R Z6696 u118 118),Z1375,Z1375⟩,⟨(R u49 Z2543 49),Z7155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,Z7745,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z763 15),(R Z5574 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6811 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z7289,Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨Z152,(R (R Z4542 u32 32) u96 96),Z152,Z152⟩,⟨(R u87 Z1053 87),Z6076,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2038,Z6968,Z2038,Z2038⟩,⟨(R Z3094 u44 44),Z7577,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4976 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1287,Z6460,Z1287,Z1287⟩,⟨Z2358,Z7076,Z2358,Z2358⟩,⟨Z3317,(R Z7671 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5265 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1404,(R Z6725 u68 68),Z1404,Z1404⟩,⟨Z2594,(R Z7200 u118 118),Z2594,Z2594⟩,⟨Z3589,Z7772,Z3589,Z3589⟩⟩,⟨⟨Z886,(R (R Z5658 u32 32) u96 96),Z886,Z886⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z6831 u68 68) u94 94),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2860,(R Z7343 u94 94),Z2860,Z2860⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z948 87),(R (R (R Z5750 u32 32) u96 96) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1923,(R (R Z6867 u68 68) u118 118),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7381 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4781,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1091 24),Z6176,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6994,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3182,(R Z7603 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z460,(R Z5069 u112 112),Z460,Z460⟩,⟨Z1307,Z6548,Z1307,Z1307⟩,⟨Z2478,Z7114,Z2478,Z2478⟩,⟨Z3418,(R Z7704 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z708,(R (R Z5365 u32 32) u96 96),Z708,Z708⟩,⟨Z1490,(R Z6756 u68 68),Z1490,Z1490⟩,⟨Z2665,(R Z7241 u94 94),Z2665,Z2665⟩,⟨Z3651,(R Z7821 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4006 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,(R Z5960 u68 68),Z978,Z978⟩,⟨(R u38 Z1940 38),Z6894,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2986 u42 42),(R Z7437 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4853 u32 32) u96 96) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z6248,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u106 Z2180 106),Z7016,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7632 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z506 u76 76),(R Z5183 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1340 u94 94),Z6620,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2531 113),Z7134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7731 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),Z5518,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1520,(R Z6778 u68 68),Z1520,Z1520⟩,⟨(R u49 Z2719 49),Z7265,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4271 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z6028 u68 68),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2004,Z6925,Z2004,Z2004⟩,⟨(R u63 Z3023 63),(R Z7472 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4923 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1265,(R Z6405 u94 94),Z1265,Z1265⟩,⟨Z2339,Z7046,Z2339,Z2339⟩,⟨(R u127 Z3258 127),Z7652,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z591 u44 44),Z5234,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1387,(R Z6704 u118 118),Z1387,Z1387⟩,⟨(R u49 Z2547 49),Z7169,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,Z7750,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5583 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6816 u68 68) u118 118),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2823 63),(R Z7296 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3773⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4549 u32 32) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u87 Z1063 87),(R Z6096 u118 118),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u38 Z2045 38),Z6972,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3125 63),(R Z7582 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,(R (R (R Z4991 u32 32) u76 76) u96 96),Z406,Z406⟩,⟨Z1291,Z6492,Z1291,Z1291⟩,⟨(R u38 Z2368 38),Z7081,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3322,(R Z7683 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z671,(R Z5300 u107 107),Z671,Z671⟩,⟨Z1414,(R Z6730 u68 68),Z1414,Z1414⟩,⟨(R u49 Z2598 49),Z7220,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,Z7779,Z3596,Z3596⟩⟩,⟨⟨Z901,(R (R Z5662 u32 32) u96 96),Z901,Z901⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z6836 u68 68) u94 94),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2870,(R Z7350 u94 94),Z2870,Z2870⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z953,(R Z5832 u112 112),Z953,Z953⟩,⟨(R u38 Z1928 38),(R (R Z6879 u68 68) u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2932 49),(R Z7395 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4791,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1096,Z6196,Z1096,Z1096⟩,⟨(R u106 Z2167 106),(R Z6999 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3194,Z7612,Z3194,Z3194⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5104 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1318,Z6560,Z1318,Z1318⟩,⟨(R u49 Z2514 49),(R Z7118 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R Z7710 u94 94) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z719,(R (R (R Z5371 u32 32) u96 96) u124 124),Z719,Z719⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6762 u68 68) u118 118),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2673 u36 36),(R Z7247 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3684,Z7829,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z983 24),(R Z5984 u68 68),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1944 38),(R Z6899 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2990 u42 42),Z7444,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4858 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1194 24),Z6264,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2204,Z7021,Z2204,Z2204⟩,⟨(R u63 Z3237 63),(R Z7639 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z5191,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1355,Z6640,Z1355,Z1355⟩,⟨(R u113 Z2535 113),(R Z7143 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,Z7735,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5536 u32 32) u96 96) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1526 u32 32),(R Z6786 u68 68),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2745 113),Z7272,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4426 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1022 u68 68) u88 88),Z6052,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2025,(R Z6935 u94 94),Z2025,Z2025⟩,⟨(R u127 Z3057 127),(R Z7486 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4935 u76 76) u124 124),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1273,Z6416,Z1273,Z1273⟩,⟨Z2345,(R Z7057 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z7660,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z5254 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1392 u95 95),(R Z6716 u68 68),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2551 49),Z7176,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,Z7756,Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5603 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R Z6821 u68 68),Z1783,Z1783⟩,⟨(R u127 Z2840 127),Z7329,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4638,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1076,Z6120,Z1076,Z1076⟩,⟨(R u100 Z2063 100),Z6978,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3140 63),(R Z7587 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1295,(R Z6511 u94 94),Z1295,Z1295⟩,⟨(R u106 Z2393 106),Z7099,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3327,(R Z7687 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z684,(R (R Z5308 u112 112) u124 124),Z684,Z684⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z6737 u68 68) u94 94),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2622 113),Z7226,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3604,(R Z7794 u118 118),Z3604,Z3604⟩⟩,⟨⟨Z905,(R (R (R Z5730 u32 32) u96 96) u124 124),Z905,Z905⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z6841 u68 68),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u24 Z2877 24),Z7355,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z912,(R (R (R Z5743 u32 32) u96 96) u112 112),Z912,Z912⟩,⟨Z1887,(R Z6856 u68 68),Z1887,Z1887⟩,⟨(R (R Z2908 u88 88) u118 118),Z7363,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z4765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1084,Z6140,Z1084,Z1084⟩,⟨(R Z2104 u42 42),(R Z6985 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),Z7593,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5050 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1300,(R (R Z6527 u94 94) u118 118),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7105 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7694 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z692,(R (R Z5329 u32 32) u96 96),Z692,Z692⟩,⟨Z1452,(R (R Z6746 u68 68) u118 118),Z1452,Z1452⟩,⟨(R u113 Z2636 113),Z7234,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3635,Z7805,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z5870 u112 112),Z967,Z967⟩,⟨(R u38 Z1933 38),Z6885,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2953 113),Z7422,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z276,Z4813,Z276,Z276⟩,⟨(R (R Z1125 u88 88) u118 118),Z6220,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z7007 u118 118),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3200,Z7620,Z3200,Z3200⟩⟩,⟨⟨Z491,(R (R Z5140 u32 32) u96 96),Z491,Z491⟩,⟨Z1330,Z6580,Z1330,Z1330⟩,⟨(R u49 Z2524 49),(R Z7125 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7717 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R Z5414 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1507,(R Z6770 u68 68),Z1507,Z1507⟩,⟨(R u100 Z2692 100),Z7254,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3704,(R Z7840 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4145 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z988 24),(R Z6000 u68 68),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1977,Z6909,Z1977,Z1977⟩,⟨(R u106 Z3008 106),Z7450,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4902,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u24 (R Z1204 u23 23) 24) u32 32),(R Z6288 u118 118),(R (R u24 (R Z1204 u23 23) 24) u32 32),(R (R u24 (R Z1204 u23 23) 24) u32 32)⟩,⟨Z2302,(R Z7034 u118 118),Z2302,Z2302⟩,⟨(R u127 Z3249 127),Z7644,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5205,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1369,(R Z6668 u118 118),Z1369,Z1369⟩,⟨(R u113 Z2540 113),(R Z7150 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,Z7741,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5541 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6807 u68 68) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2769 38),(R Z7281 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4536 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,Z6063,Z1048,Z1048⟩,⟨(R u38 Z2032 38),Z6961,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3082,Z7571,Z3082,Z3082⟩⟩,⟨⟨Z375,(R Z4967 u76 76),Z375,Z375⟩,⟨Z1283,Z6448,Z1283,Z1283⟩,⟨Z2352,Z7073,Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7667,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5262 u32 32) u96 96) u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1398,(R Z6722 u68 68),Z1398,Z1398⟩,⟨(R u113 Z2576 113),Z7185,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3575,(R Z7766 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z864,(R Z5640 u107 107),Z864,Z864⟩,⟨(R u100 Z1798 100),(R Z6828 u68 68),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7336,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5747 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z6863 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R Z7375 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z4772,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1088 24),(R Z6164 u118 118),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u106 Z2116 106),(R Z6991 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3166 127),Z7597,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5059,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,Z6540,Z1304,Z1304⟩,⟨(R Z2475 u44 44),Z7109,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3412,(R Z7701 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z697,(R Z5348 u112 112),Z697,Z697⟩,⟨Z1470,(R Z6752 u68 68),Z1470,Z1470⟩,⟨Z2654,(R Z7238 u94 94),Z2654,Z2654⟩,⟨Z3642,Z7816,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3987,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z975 24),Z5890,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1937 38),Z6891,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2965,(R Z7432 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z287,(R (R Z4838 u32 32) u96 96),Z287,Z287⟩,⟨(R u87 Z1168 87),Z6232,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7013,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3215,Z7629,Z3215,Z3215⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5146 u32 32) u96 96) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1337 u94 94),Z6604,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2528 113),Z7129,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R Z7728 u94 94) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5510 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1517,(R Z6775 u68 68),Z1517,Z1517⟩,⟨(R u49 Z2706 49),Z7259,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3719,(R Z7851 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4210 u32 32) u96 96),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1000,(R (R Z6024 u68 68) u118 118),Z1000,Z1000⟩,⟨Z1998,(R Z6915 u118 118),Z1998,Z1998⟩,⟨(R Z3013 u124 124),(R Z7466 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4917 u76 76) u112 112),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1260,Z6336,Z1260,Z1260⟩,⟨Z2326,Z7041,Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z7649,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R (R Z5224 u32 32) u96 96),Z579,Z579⟩,⟨Z1376,Z6700,Z1376,Z1376⟩,⟨(R u49 Z2544 49),(R Z7156 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,(R Z7746 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z765 15),(R Z5577 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6812 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),(R Z7290 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3764⟩⟩,⟨⟨⟨Z158,(R (R Z4544 u32 32) u96 96),Z158,Z158⟩,⟨Z1057,Z6080,Z1057,Z1057⟩,⟨Z2039,(R Z6969 u118 118),Z2039,Z2039⟩,⟨(R Z3095 u44 44),(R Z7578 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4978 u76 76),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1288,Z6472,Z1288,Z1288⟩,⟨(R u38 Z2362 38),Z7078,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3318,Z7672,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1408,(R Z6727 u68 68),Z1408,Z1408⟩,⟨(R u49 Z2595 49),Z7215,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,(R Z7774 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z887,(R (R (R Z5659 u32 32) u96 96) u112 112),Z887,Z887⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z6832 u68 68) u94 94),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u24 Z2863 24),(R Z7345 u94 94),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z949 87),(R (R Z5751 u32 32) u96 96),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z1925 38),(R Z6868 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2921 49),Z7382,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z4783,Z247,Z247⟩,⟨(R u24 Z1092 24),Z6184,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6995,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3184,Z7604,Z3184,Z3184⟩⟩,⟨⟨Z462,Z5070,Z462,Z462⟩,⟨Z1308,Z6556,Z1308,Z1308⟩,⟨(R Z2479 u44 44),Z7115,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3420,(R Z7705 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z712,(R (R (R Z5367 u32 32) u96 96) u107 107),Z712,Z712⟩,⟨Z1491,(R Z6757 u68 68),Z1491,Z1491⟩,⟨Z2669,(R Z7244 u94 94),Z2669,Z2669⟩,⟨Z3671,Z7822,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4007 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5964 u68 68),Z980,Z980⟩,⟨(R u38 Z1941 38),Z6895,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2987,(R Z7440 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4855 u32 32) u96 96) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z6252 u94 94),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u106 Z2181 106),Z7018,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7633 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z512,Z5186,Z512,Z512⟩,⟨Z1341,(R Z6624 u118 118),Z1341,Z1341⟩,⟨(R u113 Z2532 113),(R Z7135 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R (R Z7732 u94 94) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z746 79),Z5520,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1522 u32 32),(R Z6781 u68 68),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2738 113),Z7268,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4272 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1018 u88 88),Z6032,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2006,Z6929,Z2006,Z2006⟩,⟨(R u63 Z3024 63),Z7473,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4925 u76 76),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1267,(R Z6407 u94 94),Z1267,Z1267⟩,⟨Z2342,Z7050,Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z7653,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R (R Z5236 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1388 u95 95),(R Z6712 u118 118),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2548 49),(R Z7170 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3551,Z7751,Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5587 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6817 u68 68),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2829 u23 23),Z7304,(R Z2829 u23 23),(R Z2829 u23 23)⟩,Z3774⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4551 u32 32) u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u87 Z1064 87),Z6100,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z2046 38),Z6973,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3126 63),(R Z7584 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1292,(R Z6496 u94 94),Z1292,Z1292⟩,⟨(R u106 Z2380 106),Z7095,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3323,Z7684,Z3323,Z3323⟩⟩,⟨⟨Z677,(R Z5303 u112 112),Z677,Z677⟩,⟨Z1422,(R Z6731 u68 68),Z1422,Z1422⟩,⟨(R u49 Z2608 49),Z7223,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3598,Z7781,Z3598,Z3598⟩⟩,⟨⟨Z902,(R (R Z5727 u32 32) u96 96),Z902,Z902⟩,⟨(R u100 Z1856 100),(R (R (R Z6837 u68 68) u94 94) u118 118),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2871,(R (R Z7351 u94 94) u118 118),Z2871,Z2871⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z960 87),(R (R Z5853 u107 107) u112 112),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1929 38),(R Z6880 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2940 113),Z7396,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4793 u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1101,Z6200,Z1101,Z1101⟩,⟨(R u106 Z2168 106),Z7000,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3195,Z7614,Z3195,Z3195⟩⟩,⟨⟨(R Z482 u42 42),(R Z5111 u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1322,(R Z6564 u118 118),Z1322,Z1322⟩,⟨(R u49 Z2515 49),(R Z7119 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7711 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5372 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6764 u68 68),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u100 Z2679 100),Z7248,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3686,(R Z7830 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4034 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R (R Z5987 u68 68) u94 94),Z984,Z984⟩,⟨(R u38 Z1945 38),Z6900,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2991 u42 42),Z7445,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z300,(R Z4879 u112 112),Z300,Z300⟩,⟨(R u24 Z1195 24),Z6268,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2212 u44 44),Z7024,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),(R Z7640 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5192 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1362,Z6644,Z1362,Z1362⟩,⟨(R u113 Z2536 113),Z7144,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3501,Z7737,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5537 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6789 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),Z7274,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4428 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z6056,Z1023,Z1023⟩,⟨Z2027,Z6936,Z2027,Z2027⟩,⟨(R u127 Z3062 127),(R Z7488 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,(R Z4936 u76 76),Z366,Z366⟩,⟨Z1274,Z6420,Z1274,Z1274⟩,⟨Z2347,(R Z7066 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z7663,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5255,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1393 u95 95),(R Z6718 u68 68),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2569 113),(R Z7177 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3559,Z7758,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1787 u36 36),(R Z6822 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7330 u118 118),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4733 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1077 24),Z6124,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2066,Z6979,Z2066,Z2066⟩,⟨(R u127 Z3151 127),Z7588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R Z6512 u94 94),Z1296,Z1296⟩,⟨(R (R Z2398 u102 102) u112 112),Z7100,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3351,(R Z7688 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z688,(R Z5309 u112 112),Z688,Z688⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z6738 u68 68),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 Z2623 113),(R Z7227 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩,⟨⟨Z906,(R (R Z5731 u32 32) u96 96),Z906,Z906⟩,⟨Z1871,(R Z6844 u68 68),Z1871,Z1871⟩,⟨(R u24 Z2878 24),Z7359,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R (R Z5744 u32 32) u96 96),Z913,Z913⟩,⟨Z1891,(R Z6860 u68 68),Z1891,Z1891⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7368 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1085,Z6144,Z1085,Z1085⟩,⟨(R Z2107 u42 42),(R Z6988 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),Z7594,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1301,(R (R Z6528 u94 94) u118 118),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R (R Z7695 u94 94) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z693,(R Z5336 u112 112),Z693,Z693⟩,⟨Z1453,(R Z6747 u68 68),Z1453,Z1453⟩,⟨Z2645,Z7235,Z2645,Z2645⟩,⟨Z3637,Z7812,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5871 u112 112) u124 124),Z970,Z970⟩,⟨(R u38 Z1934 38),Z6886,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2956 113),(R Z7423 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z281,(R (R Z4815 u32 32) u96 96),Z281,Z281⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6225 u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7008,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3201,(R Z7621 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5142 u32 32) u96 96) u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1334,Z6588,Z1334,Z1334⟩,⟨(R u113 Z2525 113),(R (R Z7126 u94 94) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R Z7720 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z5415 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1508,(R Z6771 u68 68),Z1508,Z1508⟩,⟨(R Z2695 u124 124),(R Z7255 u118 118),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3706,(R Z7842 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4147 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z989 24),(R Z6004 u68 68),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1978,Z6910,Z1978,Z1978⟩,⟨Z3009,(R Z7451 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z331 79),(R Z4907 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R Z1205 u23 23) 24),Z6292,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2314,Z7035,Z2314,Z2314⟩,⟨(R u127 Z3250 127),Z7645,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,(R Z5206 u124 124),Z567,Z567⟩,⟨Z1370,Z6672,Z1370,Z1370⟩,⟨Z2541,Z7151,Z2541,Z2541⟩,⟨Z3521,Z7742,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R Z5562 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6808 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2773 38),Z7287,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3761⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4538 u32 32) u96 96) u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u87 Z1051 87),Z6064,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z2033 38),Z6962,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3086,Z7575,Z3086,Z3086⟩⟩,⟨⟨Z383,(R (R (R Z4968 u32 32) u76 76) u96 96),Z383,Z383⟩,⟨Z1285,(R Z6452 u94 94),Z1285,Z1285⟩,⟨(R u38 Z2356 38),Z7074,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3292 127),Z7669,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5263 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1402,(R Z6723 u68 68),Z1402,Z1402⟩,⟨(R u113 Z2577 113),(R Z7186 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3578,Z7767,Z3578,Z3578⟩⟩,⟨⟨Z875,(R Z5650 u124 124),Z875,Z875⟩,⟨(R Z1817 u107 107),(R (R Z6829 u68 68) u94 94),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7340,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u23 23),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1920 u102 102),(R Z6865 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2914 49),Z7379,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4773 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1089 24),Z6168,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2119 106),Z6992,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3175,Z7599,Z3175,Z3175⟩⟩,⟨⟨Z455,Z5061,Z455,Z455⟩,⟨Z1305,Z6541,Z1305,Z1305⟩,⟨(R Z2476 u44 44),Z7110,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3413,(R Z7702 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z702,(R (R Z5352 u32 32) u96 96),Z702,Z702⟩,⟨Z1471,(R (R Z6753 u68 68) u94 94),Z1471,Z1471⟩,⟨Z2656,(R Z7239 u94 94),Z2656,Z2656⟩,⟨Z3647,(R Z7817 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3993,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z976 24),Z5918,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1938 38),Z6892,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2978,(R Z7434 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z290,Z4846,Z290,Z290⟩,⟨(R u87 Z1171 87),Z6236,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7014 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7630 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z5147 u32 32) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1338,Z6608,Z1338,Z1338⟩,⟨(R u113 Z2529 113),Z7130,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7729 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R Z5515 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1518,(R Z6776 u68 68),Z1518,Z1518⟩,⟨(R u49 Z2707 49),Z7261,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3722,(R Z7852 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4211 u32 32) u96 96),Z88,Z88⟩,⟨Z1005,(R Z6025 u68 68),Z1005,Z1005⟩,⟨Z2001,(R Z6921 u94 94),Z2001,Z2001⟩,⟨Z3018,Z7470,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R Z4920 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1262,(R Z6344 u118 118),Z1262,Z1262⟩,⟨Z2329,(R Z7042 u94 94),Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R Z7650 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5231 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1381,(R Z6701 u118 118),Z1381,Z1381⟩,⟨(R u49 Z2545 49),Z7157,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3545,Z7747,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z767 15),Z5580,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6814 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),Z7291,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4546 u32 32) u96 96) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1058,Z6088,Z1058,Z1058⟩,⟨Z2040,Z6970,Z2040,Z2040⟩,⟨(R Z3096 u44 44),(R Z7579 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R Z4980 u32 32) u76 76) u96 96),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1289,Z6480,Z1289,Z1289⟩,⟨(R u38 Z2363 38),Z7079,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3319,Z7675,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5267 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1409,(R Z6728 u68 68),Z1409,Z1409⟩,⟨(R u49 Z2596 49),(R Z7216 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3593,Z7775,Z3593,Z3593⟩⟩,⟨⟨Z888,(R (R Z5660 u32 32) u96 96),Z888,Z888⟩,⟨(R u100 Z1850 100),(R (R Z6833 u68 68) u94 94),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u24 Z2866 24),(R Z7346 u94 94),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z950 87),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1926 38),(R Z6873 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2929 49),Z7392,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,Z4786,Z249,Z249⟩,⟨Z1094,Z6188,Z1094,Z1094⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6997,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3188,(R Z7610 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z471,Z5072,Z471,Z471⟩,⟨Z1316,Z6557,Z1316,Z1316⟩,⟨(R u49 Z2509 49),(R Z7116 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7708 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z715,(R (R (R Z5369 u32 32) u96 96) u112 112),Z715,Z715⟩,⟨Z1492,(R Z6760 u68 68),Z1492,Z1492⟩,⟨(R Z2670 u36 36),(R Z7245 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3672,Z7827,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4008 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z981 24),(R Z5968 u68 68),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1942 38),Z6897,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2988 u42 42),(R Z7441 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4856 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z6256,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u106 Z2187 106),Z7019,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7635 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5188 u112 112) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1344,Z6628,Z1344,Z1344⟩,⟨(R u113 Z2533 113),Z7136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z7733,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5521 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1523 u32 32),(R (R Z6782 u68 68) u94 94),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2743 113),Z7269,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4311,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z6036,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2007,(R Z6930 u118 118),Z2007,Z2007⟩,⟨(R u63 Z3025 63),(R Z7477 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R (R (R Z4926 u32 32) u76 76) u96 96),Z353,Z353⟩,⟨Z1268,(R Z6408 u94 94),Z1268,Z1268⟩,⟨Z2343,(R Z7051 u118 118),Z2343,Z2343⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7656,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5247 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1389 u95 95),(R Z6713 u68 68),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2549 49),Z7171,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R Z7752 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5592 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R (R Z6818 u68 68) u94 94),Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R Z7305 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩⟩,⟨⟨⟨Z194,(R (R Z4552 u32 32) u96 96),Z194,Z194⟩,⟨(R u87 Z1065 87),Z6104,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2050,Z6974,Z2050,Z2050⟩,⟨(R u63 Z3127 63),(R Z7585 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5006 u32 32) u76 76) u96 96) u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,(R Z6500 u94 94),Z1293,Z1293⟩,⟨(R u106 Z2381 106),(R Z7096 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3324,(R Z7685 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z678,Z5306,Z678,Z678⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z6735 u68 68),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2610 49),Z7224,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7792 u118 118),Z3602,Z3602⟩⟩,⟨⟨Z903,(R (R (R Z5728 u32 32) u96 96) u112 112),Z903,Z903⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6838 u68 68) u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u24 Z2872 24),Z7353,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z961 87),(R (R Z5860 u107 107) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1930 38),(R (R Z6881 u68 68) u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2943 113),(R Z7397 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4795 u112 112),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1108,Z6204,Z1108,Z1108⟩,⟨(R u106 Z2169 106),Z7001,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3196,Z7615,Z3196,Z3196⟩⟩,⟨⟨(R Z483 u42 42),Z5114,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1323,Z6568,Z1323,Z1323⟩,⟨(R u49 Z2516 49),(R Z7120 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3452,(R Z7714 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z721 u94 94),(R Z5393 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6767 u68 68),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u100 Z2683 100),Z7249,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3688,Z7831,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R (R Z5988 u68 68) u94 94),Z985,Z985⟩,⟨(R u38 Z1946 38),Z6902,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u106 Z2997 106),Z7446,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),Z6272,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2214 u44 44),Z7031,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3241 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5197 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1363,(R Z6648 u118 118),Z1363,Z1363⟩,⟨(R u113 Z2537 113),Z7145,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3503,Z7738,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5538 u32 32) u96 96) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6791 u68 68) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2756 38),Z7275,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4472 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1044 u23 23),(R Z6059 u94 94),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2028,(R Z6944 u118 118),Z2028,Z2028⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7567 u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4938 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1277,Z6424,Z1277,Z1277⟩,⟨Z2348,Z7069,Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z7664,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5256 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1394,(R Z6719 u68 68),Z1394,Z1394⟩,⟨(R u113 Z2570 113),Z7178,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,Z7763,Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5605 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1788 u36 36),(R Z6825 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),Z7331,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4735 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1078 24),(R Z6128 u94 94),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u100 Z2075 100),(R Z6980 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3152 127),Z7589,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1297,(R Z6519 u94 94),Z1297,Z1297⟩,⟨Z2401,Z7101,Z2401,Z2401⟩,⟨Z3352,(R Z7689 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z5310 u124 124),Z689,Z689⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6741 u68 68),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2624 113),Z7228,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3620,Z7800,Z3620,Z3620⟩⟩,⟨⟨Z907,(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),Z907,Z907⟩,⟨(R u38 Z1873 38),(R Z6845 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2880,(R Z7360 u118 118),Z2880,Z2880⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32645 ok32645)
