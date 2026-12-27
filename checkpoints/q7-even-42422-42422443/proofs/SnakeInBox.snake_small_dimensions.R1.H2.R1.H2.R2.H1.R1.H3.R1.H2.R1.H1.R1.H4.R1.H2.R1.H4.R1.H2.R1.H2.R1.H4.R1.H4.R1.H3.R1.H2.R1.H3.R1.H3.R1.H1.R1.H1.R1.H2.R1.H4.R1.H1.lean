import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s39053 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473695) (lf 7969876222341210996748) (lf 155655)) (node (lf 2214830097) (lf 117660831105088) (lf 120959567364166) (lf 2214830097)) (node (lf 113813212455051) (lf 7379508373079091216430) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282160193960349040712) (lf 12819005460) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217707533) (lf 3244363) (lf 7969939277134040809492) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 1080943082922672144) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 8855355988668131672116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723048) (lf 1004413780731969604) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1220629) (lf 3178869) (lf 7969939289228668715050) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1008892084880769052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 109956800512064) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 1062926485121237000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 107214597963820) (lf 7305793462074738245692) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 927840484519739436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 8855419053356566134862) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 16375513096) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 134149814779916) (lf 4630585349)) (node (lf 1482885) (lf 981896882039767116) (lf 134153975529546) (lf 1482885)) (node (lf 59928551710733) (lf 1116988373153087534) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 122606955462698) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095555379338) (lf 3424597) (lf 1062947375842476070) (lf 918820095555379338)) (node (lf 1482805) (lf 819734302656217104) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 9150593965840568942644) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880243) (lf 14966931530) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966046916740) (lf 3416479) (lf 8707755013380910923826) (lf 98966046916740)) (node (lf 35738222026781) (lf 8264961085922410414108) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626072694811) (lf 1117005965339246656) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056315) (lf 93462246801416) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 878300895061114926) (lf 115461338054716) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 102258876825644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942040) (lf 9150666042126304673878) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249018097) (lf 7231790286609372577804) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1140924423) (lf 3424567) (lf 882786895388934164) (lf 1140924423)) (node (lf 129205167055019) (lf 131948912214083) (lf 14764802140) (lf 129205167055019)) (node (lf 130306960629901) (lf 9150593962542034059310) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 882810542271004722) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745222791) (lf 3539291) (lf 1062958370958917670) (lf 11745222791)) (node (lf 16443154611) (lf 7600959357463881646096) (lf 16443154611) (lf 16443154611)) (node (lf 103366625961301253300994070) (lf 8855337975369133785142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 112434528969722038816768052) (lf 852063) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3825393685) (lf 878300893047848976) (lf 1098981670956531768) (lf 3825393685)) (node (lf 4094074909) (lf 1116978477548437532) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 8265060189303468556360) (lf 1810525) (lf 1810525)) (node (lf 8255283261) (lf 118753161838600) (lf 8255283261) (lf 8255283261))) (node (node (lf 8117414157133615939732) (lf 98960543318068) (lf 108864805060676) (lf 8117414157133615939732)) (node (lf 1646665) (lf 918844280247222316) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1826824) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 76972793577484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11476787339) (lf 3547567) (lf 8117450179329202356244) (lf 11476787339)) (node (lf 1351139265865949196) (lf 702640711002193936) (lf 9003074078436385194076) (lf 1351139265865949196)) (node (lf 1071978770998051014) (lf 927840484519837748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 122610311200824) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 3211625) (lf 972870983906426922) (lf 1543675923)) (node (lf 3825655861) (lf 8265105194513416765456) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 927843783054721082) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1062972122370768988) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959660571) (lf 107212853051420) (lf 14764703800) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1008892084881096732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241820749) (lf 8855446071655795523656) (lf 6241820749) (lf 6241820749)) (node (lf 1056863) (lf 990899676335603720) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 7969939303522319876164) (lf 86441664369572614215221262)) (node (lf 13490503876) (lf 1080977167783411756) (lf 13490503876) (lf 13490503876)) (node (lf 16443547845) (lf 12818939916) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 972854491232010252) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 9002893890470824935436) (lf 1204357)) (node (lf 532513) (lf 136352529055808) (lf 9002956972751445442630) (lf 532513)) (node (lf 129206509461643) (lf 9150395804158429397038) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 1004423673115541524) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 8117540251321749930004) (lf 81000834017446539126980612)) (node (lf 133602945179827) (lf 6715425569931664982032) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 8265069185507607035956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663541484) (lf 1004418178778546244) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946329093) (lf 3252619) (lf 1098971775352242218) (lf 1946329093)) (node (lf 138001394393259) (lf 7527055294175667142684) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709622509769) (lf 1080973869248479296) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950812216) (lf 882786895388639240) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 13086752812) (lf 8117450201319434911804) (lf 33537050976269)) (node (lf 1026932878649893058) (lf 1080962874132037676) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843423) (lf 981902372551442516) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 118754235842568) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 8707854071681992327180) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 113262784577614) (lf 9002983996548232970314) (lf 10846928735012479320070)) (node (lf 59929625468941) (lf 8265042160611307880494) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712141) (lf 1004413778987139114) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1140973579) (lf 3424599) (lf 120952453529638) (lf 1140973579)) (node (lf 33538661834773) (lf 837748699823554576) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610133) (lf 900819985864589366) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1062972121162809418) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188435) (lf 3359103) (lf 129754318340146) (lf 188435)) (node (lf 4094124085) (lf 7379535384781250838556) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 131948912214080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 990885382684229640) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 900827139535339566) (lf 129754989428796) (lf 88521223348365)) (node (lf 113812943986823) (lf 1008908577555300396) (lf 113812943986823) (lf 113812943986823)) (node (lf 1153045214564909216) (lf 105012755791880) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 7969660049559096819724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 990873288056438804) (lf 9740205138888510980100)) (node (lf 128655344124075) (lf 1008923977362178134) (lf 16375513192) (lf 128655344124075)) (node (lf 1062970472097464460) (lf 819754093865517108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307833233612) (lf 1062972119552196658) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1187857) (lf 3408225) (lf 14764703782) (lf 1187857)) (node (lf 134702859460757) (lf 8855337954478412857360) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 9150503894947532996662) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004498612) (lf 16375513151) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3825377289) (lf 900827137522073616) (lf 972885277557686328) (lf 3825377289)) (node (lf 12685099164) (lf 8265042150715703230492) (lf 12685099164) (lf 12685099164)) (node (lf 53332555816989) (lf 9150512912042392404040) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852630077) (lf 882808885621522440) (lf 7852630077) (lf 7852630077))) (node (node (lf 270363) (lf 107214463991860) (lf 8707755023276515573828) (lf 270363)) (node (lf 57730333745223) (lf 981894675969933356) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 134153237331976) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 93467883945996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624500363) (lf 3260741) (lf 7748524305053594992660) (lf 13624500363)) (node (lf 11745452175) (lf 7895909104260166680592) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 1008905279020466228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 134153237332024) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 3178861) (lf 103365502009386) (lf 5570256915)) (node (lf 8120639543) (lf 9150666003643397701648) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769431) (lf 1116994970222854202) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107127819) (lf 107212853215260) (lf 972892974139195448) (lf 6107127819)) (node (lf 581699) (lf 8855446047466539712540) (lf 581699) (lf 581699)) (node (lf 105180088500219139439820828) (lf 963882476215369804) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 909407) (lf 945864778902454280) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 927848738104918074) (lf 972885278631592004) (lf 1564833)) (node (lf 1663051) (lf 123151745450028) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1004421473555382284) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1098955282677432332) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 7969903243938975268876) (lf 1597575)) (node (lf 6510092321) (lf 963880284506996808) (lf 1062958370959196230) (lf 6510092321)) (node (lf 8634058123378647646346) (lf 837765192497971246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 1099000914557960212) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 3457359) (lf 990873288862040084) (lf 112710479093899)) (node (lf 102816619585683) (lf 810727103401459728) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369429) (lf 1008905279020630068) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896947) (lf 1062957277017636932) (lf 7986896947) (lf 7986896947))) (node (node (lf 5704687637) (lf 3449251) (lf 7305757427780161077298) (lf 5704687637)) (node (lf 7010609527555859234970) (lf 810733699129049116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123159866687688) (lf 963882476215304256) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775554777) (lf 990873288056143880) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85835946946058649289785356) (lf 5637505059) (lf 7453376421863937851452) (lf 85835946946058649289785356)) (node (lf 1026932878448541828) (lf 900819985864507436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 1008926169741606996) (lf 1843297) (lf 1843297)) (node (lf 1056865) (lf 1098999263142838280) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 9932423188) (lf 13221666949)) (node (lf 32438747504683) (lf 1080977173353726030) (lf 120960372670546) (lf 32438747504683)) (node (lf 130305886871749) (lf 927837186387722286) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 1004418177033715754) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154239495) (lf 3178841) (lf 12616957990) (lf 3154239495)) (node (lf 64325524332597) (lf 918813493921579024) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 981884780365217846) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 14966997074) (lf 7852679253) (lf 7852679253))) (node (node (lf 5838921751) (lf 3473791) (lf 882808885621522488) (lf 5838921751)) (node (lf 35738221977645) (lf 8855274910680699322396) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733373595) (lf 1008926169741606976) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 945853783786012680) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 95663149309998) (lf 972880880585080892) (lf 121506840682637)) (node (lf 127008023109831) (lf 112155286831148) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 105015306240008) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 9002677717688710758412) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033271307) (lf 3522875) (lf 103364025614356) (lf 5033271307)) (node (lf 33538124898317) (lf 1080983770423492698) (lf 8707854110164899299410) (lf 33538124898317)) (node (lf 61028197556295) (lf 8855256909476329340980) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 122608700391480) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 3514795) (lf 1062964968028782630) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 8043708236831480463376) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1116992771199762486) (lf 118211661586583) (lf 118211661586583)) (node (lf 136355885383860) (lf 1004421478253002834) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 5973155849) (lf 963877532305375248) (lf 1098986069003108408) (lf 5973155849)) (node (lf 516151) (lf 918820091528314908) (lf 516151) (lf 516151)) (node (lf 6241869901) (lf 1080973869248577608) (lf 6241869901) (lf 6241869901)) (node (lf 14020102023849557459004) (lf 972880879511109640) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 221207) (lf 900827140072210486) (lf 8117477227315245695044) (lf 221207)) (node (lf 48933166948361) (lf 927853678659469356) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 860285394758287372) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 7305712370893166362636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740152582155) (lf 3211591) (lf 8707754996888236507156) (lf 24740152582155)) (node (lf 1433745) (lf 810727101253910544) (lf 1433745) (lf 1433745)) (node (lf 63227757748243) (lf 7600959377255090946100) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 12617244732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 3285391) (lf 107763548586026) (lf 12013707411)) (node (lf 8120705081) (lf 837755296490553372) (lf 8120705081) (lf 8120705081)) (node (lf 8120901719) (lf 918836584202731578) (lf 8120901719) (lf 8120901719)) (node (lf 16577880247) (lf 846753699786227720) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 1062968266563715128) (lf 12550643867)) (node (lf 1630403) (lf 927837185984806956) (lf 1630403) (lf 1630403)) (node (lf 123709890863261) (lf 1117004865827668044) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 1062958370958917640) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1080971125435793466) (lf 8707854102468317904964) (lf 1826971)) (node (lf 50033081278475) (lf 1080981565829988396) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 1062954524816015372) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 7748479264659274694668) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 873778601320824964) (lf 3309867) (lf 118756651761676) (lf 873778601320824964)) (node (lf 123156108116112) (lf 1117002671837872200) (lf 118760812511306) (lf 123156108116112)) (node (lf 59928551710789) (lf 927837185984954414) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 122610311200806) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3277139) (lf 93462246801446) (lf 112710479093893)) (node (lf 1089973376620331187) (lf 8855247882485865283600) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327135158341) (lf 8855401024664405458996) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 13288333382) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339626117) (lf 3187075) (lf 7305793456577180106802) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 8855247889082935050268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354476007624) (lf 1117004865827602496) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153058410315284696) (lf 93461307244552) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663780156267462668) (lf 123158389325868) (lf 9002902924058358759484) (lf 85837127663780156267462668)) (node (lf 56630687948871) (lf 963870381587218476) (lf 56630687948871) (lf 56630687948871)) (node (lf 12987084341976450695200) (lf 1117015860944044116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 666609713215078412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 7969759133148945661972) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 123151745450019) (lf 120960775323736) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 981880382318870574) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 1062954526829281322) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745239183) (lf 3391835) (lf 1098981670956531750) (lf 11745239183)) (node (lf 12685058227) (lf 1008885487811166224) (lf 12685058227) (lf 12685058227)) (node (lf 102762974726248130400518164) (lf 7527172402059630149686) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121131061) (lf 14765514844) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642887) (lf 13086916643) (lf 972880879511109688) (lf 14429642887)) (node (lf 4362575917) (lf 927827290380304412) (lf 4362575917) (lf 4362575917)) (node (lf 8191345281055680184474) (lf 1117015860944044096) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 103358120001544) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 1008913530592428078) (lf 9003002003250161090620) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 119852807749676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925349) (lf 107764957872136) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 882782497342275596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 3440961) (lf 7305793440084505690132) (lf 9597722763)) (node (lf 1351112876580225036) (lf 1117024657037197347) (lf 1062968266563846232) (lf 1351112876580225036)) (node (lf 12322920488879339945998) (lf 8264979113515059462196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927759) (lf 778296) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 3228003) (lf 6936777505910978658346) (lf 9731956877)) (node (lf 104465887019158) (lf 981863889644453904) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061571222) (lf 9150593966940080570422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573028833030750216) (lf 1080971122617221136) (lf 990902974870536248) (lf 10330573028833030750216)) (node (lf 1564847) (lf 8855355975473992138780) (lf 1564847) (lf 1564847)) (node (lf 53332555767837) (lf 9150548940839411433544) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102020550485573692) (lf 891820483057057800) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 516119) (lf 963877534855512118) (lf 120959433146436) (lf 516119)) (node (lf 12101532535098123534344) (lf 1080976068271767596) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852564549) (lf 860290892316508172) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 846753699786588172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 15944059559941) (lf 3424585) (lf 120956211920916) (lf 15944059559941)) (node (lf 16107552912) (lf 918813493921415184) (lf 16107552912) (lf 16107552912)) (node (lf 102158438020455122562727954) (lf 8855337974269622157364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 105015977771068) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013756563) (lf 3457393) (lf 118758665027626) (lf 12013756563)) (node (lf 33539064422427) (lf 927827290380140572) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 1116994970223018042) (lf 66526426865737) (lf 66526426865737)) (node (lf 9150697582724241866934) (lf 945832893064773640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 1098999263142838328) (lf 12550627467)) (node (lf 46734412161093) (lf 837768490630152236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008927827197264028) (lf 1008919572671791182) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056431) (lf 14496235528) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 112155286855744) (lf 111063962566726) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 1080987063388209196) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642341) (lf 105013293023252) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 9002857861673805905932) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 119859854393408) (lf 13288407110) (lf 4362346525)) (node (lf 129207314784459) (lf 810743596075876398) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196222757368004680) (lf 9932890132) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 24740957888517) (lf 3260747) (lf 8117513229723985657876) (lf 24740957888517)) (node (lf 92487031319405306755432466) (lf 1116971880478507024) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 9150503893848021368884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200706664) (lf 13154902084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946329107) (lf 3195253) (lf 8117540263416377835562) (lf 1946329107)) (node (lf 103916399648939) (lf 1080949679992438812) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967257) (lf 963880277192015936) (lf 8120967257) (lf 8120967257)) (node (lf 66528305946681) (lf 1098955282677071880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944730714125) (lf 107214866432044) (lf 7453367414664683094076) (lf 15944730714125)) (node (lf 97926681115943859833552900) (lf 98961684070444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778331) (lf 8855446074954330406990) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 115455700910088) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 972854492306014220) (lf 1409392645)) (node (lf 1876149) (lf 1008918479804039244) (lf 7969939306820854759498) (lf 1876149)) (node (lf 59929625468997) (lf 7527172397661583638574) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 1004406082405629994) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 3539285) (lf 103358120001574) (lf 918820095354028164)) (node (lf 33538930286643) (lf 8264961079325340647440) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 9150666023434607001652) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315731) (lf 1004418179181199434) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733704834072708) (lf 3441021) (lf 115460666966066) (lf 810733704834072708)) (node (lf 4362575931) (lf 8855256896282189807644) (lf 4362575931) (lf 4362575931)) (node (lf 67626072629275) (lf 117653516222528) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007731) (lf 846770192460890120) (lf 1007731) (lf 1007731))) (node (node (lf 103914386186381) (lf 878301994572759086) (lf 118759872987196) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 900822184887795756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764448) (lf 8855446081551400173658) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249018081) (lf 7305577262904345001996) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133315338247) (lf 3506487) (lf 9932570644) (lf 40133315338247)) (node (lf 129204361715851) (lf 131954482479188) (lf 129757136912476) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 819754092523339828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957302051044) (lf 1004410480989077554) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892706439) (lf 3277149) (lf 13556596774) (lf 13892706439)) (node (lf 134702322573461) (lf 900799095949033488) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 9150485880549023481910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 1826920) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5972877333) (lf 878301992559493136) (lf 909834881834975288) (lf 5972877333)) (node (lf 4094009373) (lf 7527172387765978988572) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817045) (lf 8855355999663247949896) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657936477) (lf 120952453529608) (lf 8657936477) (lf 8657936477))) (node (node (lf 8117414157133615939724) (lf 900818886352863267) (lf 7748524331441874059332) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 927851479636181036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 12818645000) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 1062926485121449996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13624270987) (lf 3178821) (lf 882786897804951572) (lf 13624270987)) (node (lf 1433647) (lf 7379400270195359711248) (lf 1099008059235991656) (lf 1433647)) (node (lf 999912930287337614) (lf 98961684168756) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 12818645048) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3228009) (lf 93465468141610) (lf 1812111379)) (node (lf 66524279136309) (lf 8265123208911926280208) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 102260219052090) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 1099000919389798492) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 878297595318222876) (lf 852024) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1080949679992766492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51132995575837) (lf 9150593976835685220424) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007735) (lf 1062957271447273480) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 107214866481210) (lf 8117513256112264724548) (lf 1319067)) (node (lf 118760746303684) (lf 1117005965339246636) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007269) (lf 9396019212) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 990868890009927692) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 891789699013197836) (lf 1597573)) (node (lf 794657) (lf 918844288233209928) (lf 972886378143219782) (lf 794657)) (node (lf 8634058124478226456770) (lf 819750793988456494) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 105013293416468) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136196747268) (lf 3359055) (lf 972858890352525332) (lf 81000834017453136196747268)) (node (lf 102816485367955) (lf 810727102059282448) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076883) (lf 8855364995867386429492) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990771) (lf 1004421477313478724) (lf 1990771) (lf 1990771))) (node (node (lf 3557007381) (lf 3375481) (lf 9003074050948594499626) (lf 3557007381)) (node (lf 102816351084699) (lf 7600842270470639566876) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930391) (lf 1117002666804314176) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 891794094777597960) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 109964249595948) (lf 882808888037507132) (lf 51129237020685)) (node (lf 918844288368394372) (lf 1116991671687872556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827035) (lf 1008923970718318676) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1062968266563715080) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3457327) (lf 1062926485121990668) (lf 1155205)) (node (lf 10847144907794593103878) (lf 963883583041880142) (lf 8707854105766852788298) (lf 10847144907794593103878)) (node (lf 12249124504285601153036) (lf 9150485876150976970798) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722712109) (lf 12819185706) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1140973575) (lf 3473751) (lf 129749620293670) (lf 1140973575)) (node (lf 64325524299827) (lf 7379535378184181071888) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 918834384642506806) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 1099000918181838922) (lf 2007157) (lf 2007157))) (node (node (lf 188423) (lf 3383707) (lf 134152364916786) (lf 188423)) (node (lf 33539064438813) (lf 7527109337371195686940) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439179) (lf 136347495596096) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 882803388063301640) (lf 8255332443) (lf 8255332443))) (node (node (lf 103914654638229) (lf 918841538044854318) (lf 134153036005436) (lf 103914654638229)) (node (lf 127008023060679) (lf 1080966172666970156) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 105013292728328) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8117234002149041668108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 3391803) (lf 1062930883168108564) (lf 1138699)) (node (lf 128654538793098) (lf 1080981571400237142) (lf 134156257230956) (lf 128654538793098)) (node (lf 8707854107422429315212) (lf 7896026217641687826484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957302001868) (lf 1099000916571226162) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 9346855575561) (lf 3440993) (lf 852006) (lf 9346855575561)) (node (lf 16443154581) (lf 9150485859658302554128) (lf 16443154581) (lf 16443154581)) (node (lf 135804250415303) (lf 9150512902146787754038) (lf 135804250415303) (lf 135804250415303)) (node (lf 136355885498548) (lf 16376127604) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 5972860937) (lf 927848735286345744) (lf 990899676335603768) (lf 5972860937)) (node (lf 12685050012) (lf 8855337961075482624028) (lf 12685050012) (lf 12685050012)) (node (lf 51133398294605) (lf 963880277192114248) (lf 51133398294605) (lf 51133398294605)) (node (lf 7852499005) (lf 891816085010481160) (lf 7852499005) (lf 7852499005))) (node (node (lf 270359) (lf 1008905279020490804) (lf 9002902928456405270596) (lf 270359)) (node (lf 48933166964745) (lf 1008916274136809516) (lf 48933166964745) (lf 48933166964745)) (node (lf 1089999768121016514) (lf 134155384815624) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244301) (lf 9002776796880513089548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7969885233938512265236) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 8043483056850111528976) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1080962874132135988) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 134155384815672) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3195245) (lf 7748479281151949111338) (lf 5570453523)) (node (lf 4362543157) (lf 783712100156801052) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 7527172404258653405242) (lf 6510288983) (lf 6510288983)) (node (lf 16712130775) (lf 666609712007053320) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 900827138327379996) (lf 990907372917112888) (lf 6107389979)) (node (lf 614467) (lf 9150593952646429409308) (lf 614467) (lf 614467)) (node (lf 123709890977997) (lf 981896874993287244) (lf 123709890977997) (lf 123709890977997)) (node (lf 115457138689183988937637950) (lf 972886377069330440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 107214866645050) (lf 8707836088069808390212) (lf 1269911)) (node (lf 50033081294923) (lf 131948912214060) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 1004423672578670604) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 7231970430594467725324) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 8117477196528920117260) (lf 1204363)) (node (lf 10805813393) (lf 981894683016511560) (lf 1098987168515031110) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 837765193840148526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 122608700391462) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3490127) (lf 9003001981259928535060) (lf 86321394720901)) (node (lf 133603213631667) (lf 7896017190651223769104) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 1080962874132299828) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 1062972120760156228) (lf 8255332403) (lf 8255332403))) (node (node (lf 46732801187861) (lf 3473785) (lf 103366038880306) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 7379508363183486566428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007638) (lf 981896874993221696) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283609) (lf 81370839941128) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127537679366701088780) (lf 13086916652) (lf 108864268189756) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 918834384642424876) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695256) (lf 1080983764853276756) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056833) (lf 129749620686856) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1613957) (lf 3227955) (lf 1062930883167961108) (lf 1613957)) (node (lf 25841543503883) (lf 1117005970372755534) (lf 14093713490) (lf 25841543503883)) (node (lf 112713566560397) (lf 8265069182209072152622) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 1004421475568648234) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301985295) (lf 3211609) (lf 945859281344233510) (lf 5301985295)) (node (lf 64325255864341) (lf 927820693310537744) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 1008906378532094006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679221) (lf 14497079384) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282159251) (lf 3506559) (lf 909830483788398648) (lf 12282159251)) (node (lf 35738221977629) (lf 9150422815860589019164) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003407855819) (lf 1080983764853276736) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 97863514603528) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 107214061338670) (lf 9002983988851651575868) (lf 121508719763613)) (node (lf 127007486173319) (lf 113254932676652) (lf 127007486173319) (lf 127007486173319)) (node (lf 942115) (lf 12818251784) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 801717702841647116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885902347) (lf 3350935) (lf 7969840197942238478356) (lf 2885902347)) (node (lf 59927477723179) (lf 1117012567442522202) (lf 9003002015344788996178) (lf 59927477723179)) (node (lf 43435743043599) (lf 9150404814656219037748) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 122609103093816) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784716) (lf 3539297) (lf 1098993765584617510) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 8265069165716397735952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 8855401025763917086774) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450144256008) (lf 981891930814890000) (lf 13288128568) (lf 10330428900450144256008)) (node (lf 516143) (lf 7896125283639350624284) (lf 516143) (lf 516143)) (node (lf 6241869853) (lf 1117002666804412488) (lf 6241869853) (lf 6241869853)) (node (lf 14020102023849557327932) (lf 990895278289027080) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 221199) (lf 918841538581725238) (lf 8707773037675025088580) (lf 221199)) (node (lf 57729259970569) (lf 112155823800364) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 1004400582834143244) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 97865930522636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42332338626571) (lf 3227975) (lf 111060607123476) (lf 42332338626571)) (node (lf 1974447) (lf 819734300642869264) (lf 1974447) (lf 1974447)) (node (lf 63228026183699) (lf 900818887158333492) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974385) (lf 14966816828) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3375473) (lf 108863060230186) (lf 14161191059)) (node (lf 11511308769138242404404) (lf 85766202294300) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332287332425) (lf 8265060181606887161914) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 882782497342062600) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 107212853379100) (lf 1098997064119550008) (lf 14698127515)) (node (lf 1663171) (lf 95663149137964) (lf 1663171) (lf 1663171)) (node (lf 123160135155916) (lf 8855446073854818779212) (lf 123160135155916) (lf 123160135155916)) (node (lf 2105567) (lf 1098987168514752520) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1116999922454822970) (lf 9003002007648207601732) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 1117010363385823276) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 135255904018630) (lf 1062972117002059788) (lf 135255904018630) (lf 135255904018630)) (node (lf 3391773) (lf 8117414146134136815628) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1089541) (lf 3326251) (lf 120955675049996) (lf 1089541)) (node (lf 319523) (lf 927853686511222860) (lf 120959835799626) (lf 319523)) (node (lf 42336231399437) (lf 95663149285422) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 129757338239014) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3293523) (lf 846770192460890150) (lf 702640716170477700)) (node (lf 1089971177462849682) (lf 9150395787665754980368) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 46734814781461) (lf 8855419039062914973748) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 14966898758) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 3219847) (lf 107764085456946) (lf 810733704834072708)) (node (lf 1548349) (lf 9150395794262824747036) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 113255335444544) (lf 1794139) (lf 1794139)) (node (lf 136905708437720) (lf 311304) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85837127663781805736230924) (lf 131948912074796) (lf 111063291478076) (lf 85837127663781805736230924)) (node (lf 47834057990151) (lf 1008906378532012076) (lf 47834057990151) (lf 47834057990151)) (node (lf 12987084341976450662432) (lf 1117024657037197396) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969249) (lf 6567707499954620760076) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 765693307493105684) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 123151745450051) (lf 14496366680) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 1008901980485746734) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1099000916034355242) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892722831) (lf 3440987) (lf 13153894438) (lf 13892722831)) (node (lf 103915996995733) (lf 1080943082922835984) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 7600959378354602573878) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 14764728412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 878287698908119056) (lf 990895278289027128) (lf 14429905047)) (node (lf 4362575901) (lf 85767544635420) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675162) (lf 1117024657037197376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1130536563082215610) (lf 107756703383560) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121508719730829) (lf 1080971124630487086) (lf 1062952873401057340) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 123151745286188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 122608700391432) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 891789696731234316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10403029131) (lf 3473729) (lf 107762072190996) (lf 10403029131)) (node (lf 1351139265865949226) (lf 1117024662070427760) (lf 1098997064119681112) (lf 1351139265865949226)) (node (lf 12322920488879339913230) (lf 9150422829054728552500) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927727) (lf 1826872) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 3309923) (lf 846770192461004842) (lf 10805715085)) (node (lf 135252682399922) (lf 1008885487811330064) (lf 135252682399922) (lf 135252682399922)) (node (lf 9076798002144061472918) (lf 9150666024534118629430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 1004423677678944344) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028833030733832) (lf 1116999919636250640) (lf 1062960569982206008) (lf 10330573028833030733832)) (node (lf 11806208975238779568160) (lf 9150503880653881835548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510321741) (lf 8265123239698251857992) (lf 6510321741) (lf 6510321741)) (node (lf 1056891) (lf 13153894408) (lf 1056891) (lf 1056891))) (node (node (lf 778263) (lf 981891933365026870) (lf 13154189380) (lf 778263)) (node (lf 12101532535098123517960) (lf 1117004865827602476) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443613413) (lf 1004406080392364044) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 882782497342423052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 24740152582149) (lf 3457353) (lf 9932963860) (lf 24740152582149)) (node (lf 1466419) (lf 79170474704912) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 7600977391653600460852) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 1062954528037240892) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161240211) (lf 3482023) (lf 11409358890) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 85767544471580) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 9150593969139103825978) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 972854491231649800) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 129749620686904) (lf 14698111115)) (node (lf 97926681115943860034904130) (lf 98960341893164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 121510666272924) (lf 1080977167783460942) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056415) (lf 14764703752) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 112163272884288) (lf 7748542346939895201862) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 1117015860944044076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 860290892853379092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 7305793435686459179020) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1106053) (lf 3522847) (lf 882782499758440460) (lf 1106053)) (node (lf 6509830173) (lf 123158389325888) (lf 134153707094086) (lf 6509830173)) (node (lf 120410282221707) (lf 8264952088618760306734) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282196226605860044872) (lf 14966489108) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217805837) (lf 3293515) (lf 8707809040083765051412) (lf 42334217805837)) (node (lf 102816619602099) (lf 7379481334988652527632) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 927840484922605620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194349) (lf 13154115652) (lf 16175194349) (lf 16175194349))) (node (node (lf 3556941843) (lf 3277173) (lf 9002983978956046925866) (lf 3556941843)) (node (lf 103916399648923) (lf 1116978477548273692) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 981894675969933376) (lf 8120901705) (lf 8120901705)) (node (lf 66527500640313) (lf 81367618715656) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025421) (lf 4295327779) (lf 107764756545596) (lf 33537051025421)) (node (lf 125907840344261) (lf 963869282075574316) (lf 125907840344261) (lf 125907840344261)) (node (lf 778327) (lf 9150593980134220103758) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1062964968028782600) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 8707836057283482812428) (lf 4630618117)) (node (lf 1876101) (lf 1080976073842098252) (lf 9002956974950468698186) (lf 1876101)) (node (lf 51132458639373) (lf 7600959373956556062766) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 1004410480452206634) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 3359063) (lf 458790) (lf 918820095555379332)) (node (lf 31339638579221) (lf 8855256889685120040976) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 837769590544482358) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 1004421477716131914) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966516703364) (lf 3506557) (lf 120958225186866) (lf 98966516703364)) (node (lf 33539064504365) (lf 9150404801462079504412) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 119852807913536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007723) (lf 11408850952) (lf 1007723) (lf 1007723))) (node (node (lf 121506572230797) (lf 878304193596047406) (lf 120958896275516) (lf 121506572230797)) (node (lf 118211393167559) (lf 918836583665713196) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445746397716005191840) (lf 9150593986731289870426) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248952545) (lf 81373255860236) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1140924421) (lf 3178809) (lf 945837291111645204) (lf 1140924421)) (node (lf 129205167022219) (lf 136352529055828) (lf 134155183489116) (lf 129205167022219)) (node (lf 990904631520952460) (lf 7379517383576880857140) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994218402152652) (lf 11946156082) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892968591) (lf 3318163) (lf 14093533222) (lf 13892968591)) (node (lf 12685058197) (lf 8043681215233716191248) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215052822) (lf 918834385179476022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 15838576735) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825393673) (lf 878304191582781456) (lf 13153894456) (lf 3825393673)) (node (lf 103916399665309) (lf 7600959364060951412764) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555817037) (lf 9150503904843137646664) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657936445) (lf 129749620293640) (lf 8657936445) (lf 8657936445))) (node (node (lf 8117414155484147122316) (lf 900818886352986164) (lf 7969885260326791331908) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 109956800512044) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 129755190755336) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1098955282677284876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11476885643) (lf 3195205) (lf 9002893894868871446548) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 7526974222785304559632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 963869282075672628) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 129755190755384) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3309929) (lf 1062942977796014122) (lf 3422724115)) (node (lf 4362543159) (lf 8855446040869469945872) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 1008908577555349562) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 129755190755432) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 15838576696) (lf 3959644179)) (node (lf 1597507) (lf 1116978477548601372) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 9150666034429723279432) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 1098986069003108360) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 900827140340645946) (lf 9002956971651933814852) (lf 1319063)) (node (lf 14497161414) (lf 117653516222508) (lf 14497161414) (lf 14497161414)) (node (lf 1876165) (lf 14966423564) (lf 1876165) (lf 1876165)) (node (lf 3375385) (lf 76972793724940) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 9002902897670079692812) (lf 1138823)) (node (lf 4362346513) (lf 927851487487967304) (lf 8707836089169320017990) (lf 4362346513)) (node (lf 8043708269824413548682) (lf 819750795330633774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 1062954525352886292) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3408207) (lf 8707836061681529323540) (lf 86321394720907)) (node (lf 133603213615283) (lf 7379508356586416799760) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369477) (lf 9150512901047276126260) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 1004423676336767044) (lf 7852679251) (lf 7852679251))) (node (node (lf 5704491029) (lf 3408249) (lf 11945836594) (lf 5704491029)) (node (lf 138001260109995) (lf 783712102706954268) (lf 138001260109995) (lf 138001260109995)) (node (lf 136903762043081) (lf 927853678659469376) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445145505848) (lf 9932275720) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569877) (lf 112163272884268) (lf 8707746011679214305340) (lf 51131384569877)) (node (lf 8412634141899923931268) (lf 837769590141796396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827031) (lf 1080981565829988436) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 1098997064119549960) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 1098955282677825548) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 981897981551394894) (lf 9003002010946742485066) (lf 10847144912192639614982)) (node (lf 12249124504285601103884) (lf 918829987132964910) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742765) (lf 11409285162) (lf 7315742765) (lf 7315742765))) (node (node (lf 3154255887) (lf 3490135) (lf 882808885621522470) (lf 3154255887)) (node (lf 64324987412501) (lf 8264979093723850162192) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 927841584031465526) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131123) (lf 14094426194) (lf 8121131123) (lf 8121131123))) (node (node (lf 450583) (lf 3408255) (lf 9003001997752602951730) (lf 450583)) (node (lf 4094124077) (lf 837755298235498524) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1008923970718318656) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255266875) (lf 891810587452260360) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682645) (lf 927848737299611694) (lf 7969939299124273365052) (lf 121506840682645)) (node (lf 118210990497927) (lf 1116994970222805036) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 105014769303560) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812045835) (lf 3473723) (lf 1098959680723943444) (lf 1812045835)) (node (lf 128655344099466) (lf 1117010368419266646) (lf 8117540285406610391122) (lf 128655344099466)) (node (lf 1062970472097415308) (lf 8043600170231632674868) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 105015977410616) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 3473761) (lf 15838576678) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 918813494458548240) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441649815) (lf 1008906378532257846) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004498612) (lf 16375513183) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5973155861) (lf 79170474631184) (lf 107759119401016) (lf 5973155861)) (node (lf 532543) (lf 9150485866255372320796) (lf 532543) (lf 532543)) (node (lf 6241869909) (lf 981894675970031688) (lf 6241869909) (lf 6241869909)) (node (lf 7315628093) (lf 12616957960) (lf 7315628093) (lf 7315628093))) (node (node (lf 270351) (lf 878304194132918326) (lf 111063828348996) (lf 270351)) (node (lf 57729259986953) (lf 1080973869248479276) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1004384090159480844) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 6936777489418304241676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155085) (lf 3342661) (lf 8117459186528457113620) (lf 1155085)) (node (lf 131403384971407) (lf 8264843985735028801552) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618231379) (lf 1116991671687970868) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 882810542942093372) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3244397) (lf 846770195413827626) (lf 10134659219)) (node (lf 66524816023605) (lf 810733698323677212) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882121) (lf 8855337977568157040698) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 76968364179464) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 918820090991108124) (lf 1098993765584617528) (lf 10537361555)) (node (lf 680003) (lf 95661806960684) (lf 680003) (lf 680003)) (node (lf 123709890977949) (lf 1008918473160163404) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 990900775847247880) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 963877535123947578) (lf 9002983993249698086980) (lf 1269903)) (node (lf 58829174317131) (lf 136347495596076) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 76972793782284) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 7305757406889440149516) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597579) (lf 3195179) (lf 8707773006888699510796) (lf 1597579)) (node (lf 15100813469) (lf 1008916280780783688) (lf 9003074066341757288518) (lf 15100813469)) (node (lf 1679437) (lf 900815587818078254) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1564710) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 3539279) (lf 1062930883168501780) (lf 112709673787525)) (node (lf 133603213598867) (lf 8043591143241168617488) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 1116991671688134708) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 8117414167024857743410) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 7527082315773431414812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354006221000) (lf 1008918473160097856) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284696) (lf 1062930883167813640) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736280084) (lf 117660831105068) (lf 7748524327043827548220) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 927841584031383596) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517664) (lf 1117012562409111636) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034801) (lf 134148204068872) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 6936741465019331723284) (lf 2617319431)) (node (lf 58827026554891) (lf 117660831105108) (lf 129756465823826) (lf 58827026554891)) (node (lf 130306960629963) (lf 9150512897748741242926) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 1004423674591936554) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 3277145) (lf 990895278289027110) (lf 9731956875)) (node (lf 64325524299797) (lf 79170474868752) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762089264516544363790356) (lf 1080963973643763766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131109) (lf 14496292952) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 3539327) (lf 12616958008) (lf 14429642899)) (node (lf 4362575925) (lf 900805692213428252) (lf 4362575925) (lf 4362575925)) (node (lf 120410684874907) (lf 1117012562409111616) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 1062947375842476040) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 963877534318641198) (lf 990895279094595644) (lf 103914386137229)) (node (lf 127008023044231) (lf 5637668908) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 105015977410568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 76969572352012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033385995) (lf 3375425) (lf 846758100785922068) (lf 5033385995)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 1062964968028962898) (lf 59926403964941)) (node (lf 61028197556239) (lf 837768491032854580) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584210991) (lf 516152) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 3162467) (lf 1062968266563715110) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 9150512881256066826256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 8265123229802647207990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 1062964973599031378) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573015638220111880) (lf 1008885487810928656) (lf 972886377069330488) (lf 10330573015638220111880)) (node (lf 1564859) (lf 8043699236229295472668) (lf 1564859) (lf 1564859)) (node (lf 53332555767885) (lf 8265105225299742343240) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102023849020457020) (lf 103361072824328) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 516123) (lf 927848737836482614) (lf 115461874925636) (lf 516123)) (node (lf 57730333745161) (lf 963882476215304236) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 105012756152332) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 801717706465624076) (lf 3440913) (lf 3440913)))) (node (node (node (lf 24740957888523) (lf 3293511) (lf 115458653700116) (lf 24740957888523)) (node (lf 16174669969) (lf 79169132527632) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222141603906) (lf 8043681235024925491252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946281) (lf 945860937725395004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3408241) (lf 111062083518506) (lf 12013723795)) (node (lf 1531963) (lf 900805692213264412) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1008908577555513402) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 891789696731021320) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 963877533110681628) (lf 120953259130936) (lf 12550627475)) (node (lf 1728707) (lf 1080959575597105196) (lf 1728707) (lf 1728707)) (node (lf 1008927827197264028) (lf 9150666036628746534988) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105535) (lf 13556596744) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 109964249595968) (lf 1062957271447568452) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 1008926169741606956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 1098983321835044876) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 846753702739410956) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 872488965) (lf 3391789) (lf 9396092940) (lf 872488965)) (node (lf 352291) (lf 112163272949836) (lf 13556842570) (lf 352291)) (node (lf 59929625469003) (lf 1008901980485582894) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 134155384815654) (lf 16846250187) (lf 16846250187))) (node (node (lf 7526974222789667537028) (lf 3375445) (lf 11408850982) (lf 7526974222789667537028)) (node (lf 1089973376486105234) (lf 819734301314039824) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158293) (lf 9150566944242804670516) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1004421477447696454) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 3375485) (lf 882803390479368242) (lf 85771907383428)) (node (lf 35738222026805) (lf 819740898383806492) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398278219) (lf 1008919572671742016) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200477912) (lf 129749620146184) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 86322065875085) (lf 136347495268387) (lf 7969903270327254335548) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1080963973643681836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 141302345474265) (lf 8855446079352376918102) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657969217) (lf 666609714423037964) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 97866467393556) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 123158389325908) (lf 129756868477016) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1080959575597416494) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 105015306289202) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222795) (lf 3473755) (lf 13288128550) (lf 11745222795)) (node (lf 134702859460787) (lf 1116971880478670864) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106587207) (lf 7896107283534492270646) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 14967079004) (lf 7852564565) (lf 7852564565))) (node (node (lf 963870385950048390) (lf 107212047745040) (lf 103361072824376) (lf 963870385950048390)) (node (lf 33538661785629) (lf 1008892084880932892) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029609626) (lf 918844280784126024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255348845) (lf 458760) (lf 8255348845) (lf 8255348845))) (node (node (lf 6936696433977169445004) (lf 1116999921649516590) (lf 1098981670956892220) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 131948912050220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 1564680) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 9395552268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3506497) (lf 7748515297854340235284) (lf 11476770955)) (node (lf 1351139264859291660) (lf 702640709660016656) (lf 9003074076237361938520) (lf 1351139264859291660)) (node (lf 131405532717255) (lf 900818886352961588) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 115461539381304) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170764) (lf 3342691) (lf 882798990016839722) (lf 87970662170764)) (node (lf 1107989974220161174) (lf 1080943082922999824) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 900822184887844922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 1062972122102333528) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 85764860043292) (lf 14093533240) (lf 1269787)) (node (lf 11806492703664705601592) (lf 927827290783072284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332555702301) (lf 8855419050058031251528) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056887) (lf 945863679390810120) (lf 1056887) (lf 1056887))) (node (node (lf 516111) (lf 1008913531129298998) (lf 129755526299716) (lf 516111)) (node (lf 119310502125765) (lf 113255335444524) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1004410478438940684) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 909804095509299212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 129752305074196) (lf 24740957921293)) (node (lf 92484965266054652776169490) (lf 963849490866208784) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410953375891) (lf 918833285667848244) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657386792662171752) (lf 1062972120223285308) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161436819) (lf 3506545) (lf 129753781469226) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 963856087935975452) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 918844280247222336) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 990868890009567240) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698373275) (lf 1116999920441557020) (lf 134148204068920) (lf 14698373275)) (node (lf 97926090784102505085681668) (lf 900818886352863276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160135041180) (lf 1117005965339295822) (lf 123160135041180) (lf 123160135041180)) (node (lf 2056383) (lf 851976) (lf 2056383) (lf 2056383))) (node (node (lf 1318945) (lf 113262784528448) (lf 115462009143366) (lf 1318945)) (node (lf 120410416455883) (lf 1117024657037197356) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807751488355205487820872) (lf 1004406080929234964) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 7453367388276404027404) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1138821) (lf 3162407) (lf 8707745985290935238668) (lf 1138821)) (node (lf 270353) (lf 131954482479168) (lf 8707809067571555745862) (lf 270353)) (node (lf 129206375243915) (lf 8855247898978539700270) (lf 129206375243915) (lf 129206375243915)) (node (lf 13282196226605860028488) (lf 945860935041040404) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 9002956945263654748180) (lf 81000833945388945089052676)) (node (lf 100617462112403) (lf 783705505637187600) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 7896134304032744914996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248952557) (lf 14966882372) (lf 17248952557) (lf 17248952557))) (node (node (lf 5704425491) (lf 3309941) (lf 9003001993354556440618) (lf 5704425491)) (node (lf 138001394393267) (lf 7379481341585722294300) (lf 138001394393267) (lf 138001394393267)) (node (lf 103972048137830297584173128) (lf 1008916274136809536) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943320) (lf 846758097832804360) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237069837) (lf 4496818220) (lf 7969876248729490063420) (lf 51129237069837)) (node (lf 112713432342661) (lf 1008905279020367916) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 9150666037728258162766) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1098993765584617480) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 9002983962463372509196) (lf 4630683653)) (node (lf 15302295684) (lf 1117004870861127756) (lf 8707836091368343273546) (lf 15302295684)) (node (lf 59928551661581) (lf 900815588623450158) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 1004411579963850794) (lf 7584194667) (lf 7584194667))) (node (node (lf 1171471) (lf 3408215) (lf 118753161838630) (lf 1171471)) (node (lf 64325255864371) (lf 9150404794865009737744) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 9150422830154240180278) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 1062960575552520266) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 3539325) (lf 11946229810) (lf 1237015)) (node (lf 33539064504349) (lf 837755296893321244) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357961242) (lf 123151745450048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 972870983906312200) (lf 1007707) (lf 1007707))) (node (node (lf 121508719730843) (lf 107214061174830) (lf 12617318460) (lf 121508719730843)) (node (lf 127007486189767) (lf 102260219002924) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564941984) (lf 9150666047623862812768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303889133792) (lf 7748299120674179547148) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 4899086345) (lf 3309881) (lf 972858889278521364) (lf 4899086345)) (node (lf 102266259726474) (lf 981902379597906006) (lf 15838576744) (lf 102266259726474)) (node (lf 1062962225558880396) (lf 7527091336166825705524) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957302051020) (lf 1062954527366152242) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7600842263877932630150) (lf 3375457) (lf 14496235558) (lf 7600842263877932630150)) (node (lf 16443220149) (lf 8265042144118633463824) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 8265060179407863906358) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885498596) (lf 15839518828) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5972877321) (lf 107212047908880) (lf 945863679390810168) (lf 5972877321)) (node (lf 12685099188) (lf 900805693018800156) (lf 12685099188) (lf 12685099188)) (node (lf 6510321755) (lf 927851480038883400) (lf 6510321755) (lf 6510321755)) (node (lf 7852630109) (lf 134148203675656) (lf 7852630109) (lf 7852630109))) (node (node (lf 8117414157133615890572) (lf 927848737702264884) (lf 8117459212916736180292) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 963880277192015916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 129757338238984) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 765688906225369100) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624369291) (lf 3227973) (lf 108861583835156) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 702640712344371216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 981883680853590068) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 129757338239032) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3342697) (lf 7231970447087142141994) (lf 5570207763)) (node (lf 66524816023607) (lf 9150593946049359642640) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 1080966172667019322) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130803) (lf 134153237332072) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127827) (lf 878304192388087836) (lf 16375513144) (lf 6107127827)) (node (lf 565315) (lf 8265123215508996046876) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 927853679062138956) (lf 6241755165) (lf 6241755165)) (node (lf 974959) (lf 13288128520) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 918841538850160698) (lf 8117540277710028996676) (lf 1319055)) (node (lf 14497161412) (lf 119852807913516) (lf 14497161412) (lf 14497161412)) (node (lf 1892455) (lf 1004418175020449804) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 1062926485121597452) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 111060070252556) (lf 1204359)) (node (lf 6509830161) (lf 109964249694280) (lf 990900776652734534) (lf 6509830161)) (node (lf 8634004080183119200394) (lf 9150404811357684154414) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 1062972117538930708) (lf 7181262891) (lf 7181262891))) (node (node (lf 112709673787531) (lf 3440975) (lf 9002983966861419020308) (lf 112709673787531)) (node (lf 133602810945683) (lf 7527082309176361648144) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327403610195) (lf 963869282075836468) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679219) (lf 107764958167108) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704425477) (lf 3424633) (lf 7231970451485188653106) (lf 5704425477)) (node (lf 138001260044443) (lf 6862999529118679597084) (lf 138001260044443) (lf 138001260044443)) (node (lf 136904298930377) (lf 112155823800384) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955257345633878072) (lf 945837291111350280) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51131384569869) (lf 113262784528428) (lf 9002893916859104002108) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 100059853537324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827023) (lf 1117010363385823316) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 120953259130888) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1220741) (lf 3162419) (lf 9003074034455920082956) (lf 1220741)) (node (lf 1400875) (lf 1008919579315667022) (lf 118761349382226) (lf 1400875)) (node (lf 121509793849541) (lf 8265060175009817395246) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 14966669354) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 3539287) (lf 891816085010481190) (lf 5301739535)) (node (lf 33538930286613) (lf 900799095143661584) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 100061195796534) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 14093639762) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 712727) (lf 3441023) (lf 1062947375842918450) (lf 712727)) (node (lf 4094124061) (lf 8264979100320919928860) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 1080981565829988416) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 11945787400) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638221) (lf 95663149137955) (lf 9002956967253887303740) (lf 103914654638221)) (node (lf 127007083520135) (lf 109955995140140) (lf 127007083520135) (lf 127007083520135)) (node (lf 942183) (lf 122606955347976) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885787659) (lf 3506491) (lf 7231970434992514236436) (lf 2885787659)) (node (lf 1053944579064422538) (lf 1008926176385433690) (lf 9002984000946279481426) (lf 1053944579064422538)) (node (lf 1695823) (lf 8264961099116549947444) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 107764957872184) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035172900632860393480) (lf 3490145) (lf 16375513126) (lf 10035172900632860393480)) (node (lf 1499191) (lf 8265060158517142978576) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1080963973643927606) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615604) (lf 16376389748) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3825475593) (lf 107212048072720) (lf 1062957271447273528) (lf 3825475593)) (node (lf 516155) (lf 7600977378459460927516) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 1008916274136907848) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102023849557459036) (lf 945859281344233480) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 778273) (lf 107214598045750) (lf 7969903274725300846660) (lf 778273)) (node (lf 57730333745221) (lf 1117002666804314156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 122604942049292) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 7231925394598193938444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 15944059559947) (lf 3162439) (lf 891794097059708948) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 9150287701274697891856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 7527172400960118521908) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 12819333180) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 3342701) (lf 9002857878166480322602) (lf 10403094675)) (node (lf 8120639541) (lf 819740897712635932) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9150485882748046737466) (lf 5973401673) (lf 5973401673)) (node (lf 16577880279) (lf 801717702841434120) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 918820090991370268) (lf 118754235842616) (lf 10537361547)) (node (lf 1614019) (lf 900815587817930796) (lf 1614019) (lf 1614019)) (node (lf 121510733389981) (lf 1080976068271833164) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 108858631045128) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1008913531397734458) (lf 990899677141106756) (lf 1564827)) (node (lf 58829979639883) (lf 1008923970718318636) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 105012756545548) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 103363488743436) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 115458116829196) (lf 1597587)) (node (lf 15100813457) (lf 1080973874818842696) (lf 115462277578826) (lf 15100813457)) (node (lf 51132458688581) (lf 918829986595995694) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 122609640030246) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479126669) (lf 3162451) (lf 1098959680724336660) (lf 112710479126669)) (node (lf 837769598330101906) (lf 8264952072126085890064) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51132995624981) (lf 8265105214304626065460) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 3539321) (lf 8707709977384637136946) (lf 99516339626131)) (node (lf 9224227824150619963546) (lf 8264952078723155656732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570696) (lf 1080976068271767616) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200477940) (lf 1098959680723648520) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85837127663781805736280076) (lf 119859854393388) (lf 891816087292264508) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 100061195714604) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471084095537184) (lf 1080987063388209236) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 1099008059235991560) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 93468420816916) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 119859854393428) (lf 134154512400466) (lf 90068884532267570048622626)) (node (lf 121509793849485) (lf 963865983540953134) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 105014769811498) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956871) (lf 3359067) (lf 1062952873400696870) (lf 9731956871)) (node (lf 11363716799950966136852) (lf 963849490866372624) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400632852) (lf 1116992771199598646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 14967046232) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159239) (lf 107214597963811) (lf 945859281344233528) (lf 12282159239)) (node (lf 35738221912093) (lf 918820090991345692) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675210) (lf 1080987063388209216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1098976173398310920) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 981891932828155950) (lf 8707854098070271393852) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 117653516058668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 122608163454984) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 846753699786440716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033517067) (lf 3408193) (lf 9002857866071852417044) (lf 5033517067)) (node (lf 59927477723149) (lf 1117015865977405536) (lf 9003002018643323879512) (lf 59927477723149)) (node (lf 12322848423038629232654) (lf 837768492375031860) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449960527) (lf 1564728) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224996691971768328) (lf 3195235) (lf 129749620686886) (lf 1224996691971768328)) (node (lf 93696104730988573316399126) (lf 963849490866536464) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 8855446061760190873654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1062972121699680338) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573028833030750228) (lf 1008885487811190800) (lf 13556596792) (lf 10330573028833030750228)) (node (lf 1564855) (lf 8265060165114212745244) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 8855401035659521736776) (lf 6510321749) (lf 6510321749)) (node (lf 14020074998952721350716) (lf 1062952873400696840) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 188431) (lf 107214598209590) (lf 118760409858116) (lf 188431)) (node (lf 12101460469257547055112) (lf 1008918473160097836) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693637) (lf 122604942196748) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 8707664920497642422284) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143932939) (lf 3375433) (lf 118757188632596) (lf 42333143932939)) (node (lf 1974417) (lf 900799095143497744) (lf 1974417) (lf 1974417)) (node (lf 102158438002440724053245970) (lf 8265042163909842763828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 1004423675799896124) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161207443) (lf 3441009) (lf 7969903260431649685546) (lf 14161207443)) (node (lf 33539064487979) (lf 918820090991181852) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 1080966172667183162) (lf 6510288981) (lf 6510288981)) (node (lf 16577650871) (lf 9395339272) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 1062970465587003448) (lf 14698111123)) (node (lf 1613893) (lf 819754091852234796) (lf 1613893) (lf 1613893)) (node (lf 123160135155868) (lf 981897974504915022) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056439) (lf 14093533192) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 112155286831139) (lf 1098986069003403332) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1080983764853276716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243913) (lf 1099000914021089292) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 8707709956493916209164) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1409359877) (lf 3440941) (lf 129751768203276) (lf 1409359877)) (node (lf 417827) (lf 963882483530252364) (lf 129755928952906) (lf 417827)) (node (lf 51132458688525) (lf 1080959575597252654) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 105014769418282) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 3391829) (lf 1098971775351734310) (lf 918813498284261508)) (node (lf 1089973376620322962) (lf 7379517363785671557136) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133264076869) (lf 8855446060660679245876) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880275) (lf 13556768842) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966516703378) (lf 3391869) (lf 891810589734125618) (lf 98966516703378)) (node (lf 35738222026797) (lf 7527091322972686172188) (lf 35738222026797) (lf 35738222026797)) (node (lf 50033349713947) (lf 1080977167783411776) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754200461528) (lf 134148203528200) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 103914386186389) (lf 136352529055788) (lf 8117477222917199183932) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 1116992771199516716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 9150593984532266614870) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657838145) (lf 6936642381429482881036) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 108861718642823) (lf 3359031) (lf 846758097833099284) (lf 108861718642823)) (node (lf 102816082649227) (lf 131948912214051) (lf 134154915053656) (lf 102816082649227)) (node (lf 130305886822541) (lf 1116988373153251374) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 860290894866645042) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706443) (lf 3490139) (lf 972886377069330470) (lf 13892706443)) (node (lf 12148170901) (lf 7527172381168909221904) (lf 12148170901) (lf 12148170901)) (node (lf 65426780905495) (lf 8265042165009354391606) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 1564776) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675913) (lf 878297594512916496) (lf 1062952873400696888) (lf 1543675913)) (node (lf 4094074925) (lf 1080949679992602652) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 8043699260418551283784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255283293) (lf 115454224302088) (lf 8255283293) (lf 8255283293))) (node (node (lf 8117288054694580748428) (lf 98960341893155) (lf 9003074060844199149628) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 136347495432236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 778248) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 972854491231862796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3522881) (lf 7969876226739257507860) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 6641530507245635469328) (lf 1098999263142936668) (lf 11068532865973856059404)) (node (lf 113813078204559) (lf 918833285130879028) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 122609640030264) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3178857) (lf 11408965674) (lf 1204243)) (node (lf 135252682399894) (lf 1116971880478834704) (lf 135252682399894) (lf 135252682399894)) (node (lf 1777753) (lf 918836583665762362) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 1099000919121363032) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378251) (lf 85766403620892) (lf 14496235576) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 981870486714220572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321693) (lf 9150566955237920948296) (lf 6510321693) (lf 6510321693)) (node (lf 1056879) (lf 972885277557686280) (lf 1056879) (lf 1056879))) (node (node (lf 778255) (lf 1080971125167358006) (lf 134153572876356) (lf 778255)) (node (lf 118760746303684) (lf 963883575726948396) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941733) (lf 1004411577950584844) (lf 1941733) (lf 1941733)) (node (lf 3195157) (lf 9395699724) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 134150351650836) (lf 42333143965709)) (node (lf 92487031319406406334308386) (lf 1008885487811002384) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605092909203) (lf 8265060178308352278580) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723052) (lf 1099000917242314812) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 134151828045866) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 981870486713892892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 927851479636181056) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 76972793364488) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 107214061027372) (lf 1099008059235991608) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 918833285130780716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 8265123242996786741326) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 15838576648) (lf 2023663) (lf 2023663))) (node (node (lf 270365) (lf 13086916672) (lf 118760544075846) (lf 270365)) (node (lf 129206509478091) (lf 810743594733699118) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196226605860044900) (lf 882810540257738772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 107761535320076) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p39053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162c29e527986e649e22d1c5890b4516862c485a08b4f16242d3534586ea4d12969c58d25a54b761ab92dca70b00c494e53838372047a9c0c15726ff232c3f4c9110fd11ff63fe81e0a6fb009c1c0537b8a9a3252456c8d1115921064888840a6f31b041c0937790d6241a9bad0b7213609547db537384d24dc6030824a8fc31f8448352a38bba4a8a9b7c0c1017a00621c0c36707014db62c0879f0b2d47868f0848f0952129482e51e1a3c2127424c905ea3c3420425891e0890b0dd4242536b866e15649a7536984060c849b3c1610329478e24e91e283971e5c2c2936108da22dc45c892b1242231c45393270396130a9b2c8d3032a1fe643087f8a6c7065412b8192a69f08449a7536182d61cbc2368526a6bf0904189459b8b02166a9aec6610cbe172a9adc8cb121f24444875359a6b24d6c0c6818f1dd54d6e78881891df94d667838ef103163d4a9abd06523da12448f25355a12647cc24d9252890b1a9c2424b33975a2d04599831f16094d4e2c686f30756136a9a8d057235e126c8c7448581fa12127cfcff11f3e126c7f5534f8b021e7c2cb92f325094d0e1b986210b952eb69a18bbf06422eb296bc02d25ad0c561aa83149037214c40d4391885e0e429a6c03307214d2e0798486a69316342c48512a68f0a7c00c823f02f20c5a9a2c58b0b1a1202140c21f05014d0e195833719d14d061ba80f309094cfe1ba8484a67b23943e2c8c50f8949d63c1878124e94cee0568266862f0d5418b520b82e2070a8f4c62100d209328e2c5e30582089a629cc53047540a62e98602a02719b433485ca86fb0d9c1be423b843a013c11d45a98f4a16a2801cabf168601f45e04fa99f5247a41e691c4902709544094fa987a60f1c9054f9d9f5205440a58f9c9f533f840a48fa89ffb3ff48099003083240a2809cffd2026105c803501587a6174c1c05013883a3ff680a901308463ff2629d2a90f91310e941933b18860bc4629533b85ca0ba4636411b805e046a99cc7770eda1c7299bc3550d321a7418c52a186d6183c9509330a66b107c20d91f0a66700949975331843a015c11d532f8bae0e0a409c4270bae18341b3821d009e009411d8813070521ae462886a8d93178c36447e1918a1f82996c02b044d4cae2ed86c88fc721b442987e2a65316fc2e0873aa64f13d42cb44658b1202ec23253258caa0d4c056826486c31e441a6821106720d82991c6550c6619fa990c5810f36166298fc26f00c60314207482f923220ba98ec6330c622f5a98dc0bb01b94c6698c91dd0bb2492a98cc5d50bae477a169c35105a54c5e38f8864a62b008400e8ffea5e30d34978531380420dfa988c371007603141df530fa3ae109c80c530d8b1a192c00c816d03f520964958824a61707a40fc80dca56323243f9c9210fe50296958888a8143028400380a4a613017c2075301a612477498091cca6134c2420d8419203d4c2690f8427201d4c1e7ad8f7f08323dd2982c1d301a54c0e0b18528a603108420c8ffea577163c06292baa5ff017c20852fd9eb63dfc2138ef6a5f74bec8ee8425203d4bee21184291ffd4be680d9243084e476297bc6150c894bd62c0821125e21664979c85d119f234446752f184220d8a977c029257e0062976c72f02d60bfa975c3550e6e197c3c452e98b160d5439c8788838f1a9c07e829a838b07140f181c6a5cf0ab425880e502291f062f6803907411c7e48d87c08e371c7c3b7871aa5cb16d4474891911a94b8e305863aa5c3183412a863aa5bf026c0ce81a903f54b6e43388ed921223b2409d2db10254b7637b813b05b921f643e92db9232218a96cc5d9004e12c41c152d7887a0e4296ac49d01ce0452969c6f702761362968c02d07194b3e38692cd8fda234448a483f8c2e172c00a824c824b0d4409686db05aa1c3441f892b1215047e0928009023d4b2e02e809aa59316242d452c786e61884034840ea58b40fc163904ca5871cdc18952c18236004c95f80db01354afe07780ed03f54af6417891912014aae3018807a556201a95dc66f08c94ae62c7866f08d10e2e1b7838aa56f1d2485848118b1e11923dec7bd10214ad64078875918a21d2959c76b0d0224a4958c92b11e54abe48c887c90df0dbc1c847ab8f5621ba956c86f2557246446f529d86de4a72954c91910254a9e0098122913321c443f47b58f6a2262952c5e9073d4a8e21d839091c3180c3d7c7af11c120d63da883490e31ebc438438f86de0e3a404c809123620c2950c3f70f72206294fc91b10114a762f08390910b03c409147b98f72221294dc8091236205294cc7950e114a5e48c8806a52b007480e48339066205e4848816a52717ac301529181ae4a3e46687d791f61f5a325c13502720062323c64b0b72191a946c13702660062945c0ad01a910ae31c808108554a262c583fd08c907760ee81d30e520c043aa9287909224ac48e5285869a0d82368c07d01991b2e36885bb0d954a0e17782eb05c232da192c32519c54a062118f7aa4ff03c493ec69d053549ee0f281eb038549e60b78173082149de93b915b084e450a93bc4210836453a93ac1a1035a07ea939c1e703da070a938c4ab092645b27b5c3c507a60f3c7b5526f944211b450f526d8eea1db40b88314a4d703c400c85c90539499e0169266a4d300a4091526788660e42932c21106bd) (ReplayFast.packedGroup 6 0x81403e9387279223340e987d701a51b8e37281310989196e3948161069e157c3c882050b02231c46488490fe6241418082ff032a065c3aa875325ce013c306868f01ca01fc31d88e9255220bc46a823905021b8c32d88d8a82f240405587a8a783194c9e05415815e116c1e68680a82716ec14d5411815a503e94293d101a50a563998175052a0c62a06d3b50cfd502e3f987fca8131fe4493540782d61cbc18054058fea034aa01c16b0a51500614882d8a7ff0ff464e53fd84960c629fdd3930b314c169828196a7f3199434453f78bba0e229fad3d125094fce0978158a7e31e4c94253ef842a15c42d34c958a8215ac64e8c9502c61c9c2938195093a1d4a9f6c1730a794fae3298458a7d307b406e53e782c6154c9f2c7270a514ebe942885710b6241447c867f0eca4ebc3aa53e390a624929f0c2170b4d4f2610293c8a63f4c7c9e253bb8f1e2e2c1a386330e7219fc29e865327754f7e1fe92baa7a71e3c9e99386a7571ca480a8655046223cc4128849275609920eec7290eaa077448e882504c94f761fe93db82fa1ce429e53d9821a0652341c3a508ce1dfc26d467d8d061d7c33e53d784064f529e9c8c9119a241447c93d2a7ab1e7494253d38eaa1d9433f53d18fb221729e7d28504c24f36410885aa7971e7c94253c9a70e4f1e9588196a78b1e7c94293c3a5e616629e0c0af08b14efe3eb80d4a77b23e434053bb87fa32329dcc05f01454ede329839508b54ed642f88fea7674e842cd53b18fda21729d7c56119294eb60dd85a6a757074c18053a982c61c9c9d3c46d0a4d4e963298680a74716649d0c8cf11f94e7e99780d4a73b222c3e8539b8aca3252133c65d04cd1fd63eb87f4a7331ed443453978e4e149a9cac59727271d549c8c90511914e3e94780d4a71b24143aa538b812e06fa9b0c86b10054d7e46c88c6a6af01840348810a6771edc4015291a5224e1a99ac1e111b94cce069867f265f1f6c47f53278cc6119a991c5d926f14c7e2ab8c94a627198c3445303874a136a47dc72711f54bee05780d4a5f31e4497ac55f0b2d214642888d2a5cf1d4c2ea8754a58300a496052df80524b7a0e5c6d903954a961b9931ea54347849ab52658f2e4c9a80ac78f264504961748124926b0d3497a4933a5f64be2368c2010da124c62c19360925f0d649af492b88424cd2490c4272665247e01090149237015c950439186e60e4248cc353267524461b3932e92130d9c98948fb8b064c0a468c3692549231601392e684fb087c13e4363869a0d8a132c35304c908de10e8236847b087411e4239843a08e21fdc36b07f522fe106928a8b3316042cc439d86d20e721d0c36907410b561a882d4845b086c116422b843608aa114c21b0451099e1a9826687ef0dac1fb42d786a20b5a17ec34f05f90a0e10f828284ff087c13f4861869a49921afc34d06bd0d761a6835c86b70d341ad437f86ce0dfa1bdc36706f50e0e1b3838288ef0db423b439f86d20e7a1d1c369074511d61b684748a53160c29444598b0e1162292c5830a491ffe43087fe90bf218442f485190c22142416c86110591fbe43087ee8fb721843ed41e191a207823fbc8d10fed2226468888891272344449485391a222fa3ecc8d10fb11fb646887ec8007214c00147cf90a61f3a3e3c8530f8d20e642988388f6f23143db47cd918a1f3244dc8c5113523e647d88f8912323ec448487b91f621ea415c8fb1055208647d882091432444450483d922220f2454c911115121e64888878920b248448f48b9924222e244fc921113d221e490888690972484425483b924220ea40ec9211039236649588d88f7724ac3dd48b7925622da452c92b1149222e495888a909324ac42448f191e22412461c8f1118522d647888b49103242444047cb92121f2a459c91b1165235648c88d48f5324643d448979232225a3b5c9310ed524b649a876a925324b43b548dd92661daa46dc92f0ed52366494876a8b6b23642da48d791ae16d246ac8d50b69201646e85b49007236c2da41e190060782400c80103c11ffe40281e08ff71ffc0f047bb8ff60782001c7bb00051ede3db80028f671ecc00147b18f62000a3d6c7ad00051ea63d48002a71300c443742fb869e0bea17fc34f05fd0c061a783008a4f160c29344c38b0a130a260c585098113162c284c488af161c22b445b8b0e116a1fac36b07e90fe61b583f887e70dac1f9447986da11e22cbc5810b2d164e2c085928b2b16042ca52a386de4a8a9b6c21126d916a62c485a8a5af0dbc96b534d86de4d329a5c37526954e1e1079320a5e31e7c97853318c1e4cc297fc37325fd4b661b392d8a5db0d3c976530986e64c223e0c3690f814b461b792d0a5870d54961426f86b209ba234c58f08d1499e1b99266871b0dbc1c645378b1614da1c4c36f0711104e1b98412881b0dcc206440b86e6102a231c58f08c511862c7846088cf163c23342db86ae0b6a16fc35705bd12061ba848086330d5418c431386aa0c4a188c355062112261ba848889070dd424143bd86e20ef226ec58d09b9136e2c684da89b3163426c42d986ae0b6216ec35705b90efe1b883be87770dc41dd43b786e20eda1dcc3710771103e1b9840e88230dcc208448786ea121a26ac58d09a9135e2c684d68b4b16242d2453f8b1614fa29dc58b0a7514e62c585388a7b)) (q (ReplayFast.packedGroup 6 0x54760318059088d52ae10780af2956166aa8dc0970426070aa8cc6d9025e082c0ab87e5114a1314a8bc39307c154560be87390a75527e3c8949e82b7082c023815aaa2702d405b8018aa231e8ca84415fa7a20d8a03bc07702be065aa87c16105ff1ca417f550d8f22151c2cc550b8a8a0fac90d5509842a1692a83c217259154163cf88951116217c46392f102a2166aa81c79f2a0151ee107947aaa03083c2cd54ff8dca04c416a544b868608c4a2554fd825e1b6426154fba51a006414382dca9ef194c33f52ef80ba4bba98ed4f7263a2fe29e3d3c70b2d53e6174812d0db60b52a7bd31d0c7235caa7ad4f522f61c0c93154f58dfe1c148bf54f389e213f46c554f18a8e157c57f54ef82761372a76c6d90e1153ae096812f173147467fe892b23a2109c91554e981f603dc0fd54e78a0213dc6a954e582e20d140de54e384120cd43c982eb06bd228e25b889d114622dc3f7852703a20552a70c7930e4e1544a2054df86aa05c40fd54dd8ada169aa6dc171062d53661098097016e0372a6bc173080614f2a6ac04728e1534e2ab84f7269d2e2e12586671715534633780c508cd52660989498a80f0c7c1189406a99f0afca2e54cd83564afaa65c0310241532618094c7a98a4a129e5c21104620c7c397816b27960c04a62c84b10ad530e02e94c0a817502c1bf54c18c2e092aa5fc21127951b3634e86cca8db2364a36530584021f643fb9304a97b513ca5dd28f01a552e640080d28287083c2c080d50fa21f5c3dd88cd0286166aa5bc035045952d60238158a96716ec99654b18c3e0932a57c10b03fe0652421c7270ea91fb60ac87ed1085522ea458194a95b04cc16c54ab88b252a644888cca94f177c32154a581e20a5aa51c13b09b552862ab93d2a93f165c9c88752a93b02bc0568c3483bb08c40ee53fb8f224feaa4dc37506e614e2a4cc6e505a5525e202817b0a79523e1fe948ea92b1e3c100863300fa4ccaa49c6e527774eec44754918ffe22529ced39d01a9523e3b687710a7a07b4408548da812065aa45c7f7109d4f4e31993d2a91300d42f5933aa90f194ca1754858052026aa41c7af11ad1ee622d84590bd21ee41fc542385c250c2a05c603275f1ebc432531f825e502a651c4f726d9328610a9448992b508c1b14c83a366414c258918698db4e442cb4c5b8fd221641b14b8b8c42204254dc5f1077910ae2158a9b18b6025c6418c6d17164ebc19c8c9498b710ac62d82771945316e98f8ca118da2e2c19c8a9b275e19cc31991a918b6191a98fcc6d1716084498f547982e615b40e1539b82fa0c5258dc5b90b8a1b3254dcb1b15364e6a9ffc41b23354e6e641842b275e2e2c1a18c958c7246a4646c2770c8d2a6e54d8b1b275e2e2c1a1939a9813177c1134a9b963607fc58d8a9b289e32845c5834318da51543c9885d10ae214c3fb890519292a6e469885f28aa31b2444c8a9119510aea3c8b8b15364ebc636820d0f260ce4a41806d2822503c60480af191a4aec9ff8ca1042a10ac2d387a5194618cc8d484390c8d10ae6368a9b041a2e2c19c8793290601b4a0780af191a504460492bb27fe32841f4928510ba2224a3c85410ae210ac64153ffa78a156c2a393ff1905520e5c58c6d06722a6c1069479275e4c7c7f78ca10102316c641547997162a6c58d807d28f231b29bdc8b91191327610a85712891316e10a93af0ae2070c905817318b63274191937b23495206942947f832e51f63fb885ca8f702bc069547995360804a2a885d0fee1f6419d945101a64c1460480af0ace154c6468c8327be32729cdd39b234951de3189456a8eb0fa495d47b3914a231c2cd4129825604a414088350f6551ce0b6816f003151c60968158a8df149c247874e90031f5c400488d91722232a36c8f30cfd056e2cd937f02b5517e32a80ad118e233441287d711f24c94a2f80d291df1f3c477546b8f260ce4a1e54698dde1e22a33c3eb28cb197422c54638d421e22a30c65d04c9517e12a867ea8bb00bc113531f86724c7aa2dc85d119e166a3dcc7b91005516639b8316a8af02b432a9332a8ab0cec9f854538fae514232dc32f0cb5514605680d2a89f157ca26c7910b31506619d9418a89705843948300a8931e942d354478c2e0922a22c379239950ce2f0838ea75f4ebc13b9432a8871e4ca20543395364ebc1a5831b28661e9410a8c6d041a169c2a085710ada320c64e87930e4e2e2c31c9441a50a1d54a1fc90510ad50f61068081281d50ee1188300a86b224c46e53bb915213129d7cc6d275e50d454d53afa776320c651831b0f1e18c4636820d275d4eee9dd8a9b18da50d61388c0919460c6c5c5901511fe217c10493d4a7774eec1068c6ca777328c3c7834b286a15c418d8b8b0c6631b41a393d502e2215c42d890511f219fc9dd8765193a4dec3aa5439808e0352a1acca1063650d4641855b18da50de10893c4a86b3284651834b063631b410894350a82151c64e817327aa4ed49dd543598da084418d93c4a7674ecc33f543399420c6c54d820f263e31b2a18c20f008e14042cd937f02b123ae3d788eaa85f0fa422c542d805a0e2aa15c1d3281d50a6023850101ae509e947859a8a531cbc1f58528a84b0d7ca11d3b102b1508694682dea83f02cc22d541d8c664ccaa0dc55f11d15066101855f27894f2639c853e91d3) (q (ReplayFast.packedGroup 6 0x125476755f3ac9a3af4750851d2be61dcc3c0858b0e2e3652af9cebd2c9a3a84afc95f30b1216342c596471dbe3b642459654ac8f3b0c37f8ed1092a591a75bceb72cae3b7aa48d49108b159664498458ac7702bc107942701a9240eb1d808691c323844814eb78dfe3adab2bc7051cd5595628e8d9109d23622b29c0f1053959462c4858d0782145ab27c5df299d38662f58e18ac9b582c702564b8c2e190ab24d3a10cfd591e28e85890b1636442c68d8909d63adab22c7af0bf9590e2f19641858e089ab1fc4352bd558f6383890f11b515e62208578ac771f0c0245639807217b41cf5565805a1774ab256378f6222041fb54f38a0653cab1ac181023d58ce097820b09d658c63c893810b2d58be2c4858b087a15caac2c5b72b0958b621d962b8bba4e22b14c41b0705589e2e28488ac4b06e42ba56238b16163cb10c0690c42104ab0fc69d05395876006809aac3724143a856198bc64cb2b0bc303068d58562c6858b0b1e0edc1dc85bf001a104ab09c425070558460788120ac1f1a74367560d81665182b05c02f2b0d22ce4598864ac13039c346933a8f871f2c3e156078f3a194c10693bda77a0d8ab02c79b270e580e9d08680ac031f2c3d855ff867251029ded3bd10b557f6108879f0e4e151c19a95332bf750fc3a94c9789e2325aafcc58d0b1657da08dc0f102354d1634d9344abef03cc24155f5837215daaf9c6fb269157c62ef945cabdf177caf6c2c528b957ae2c5858f0c2a102aaf4c6472bcf190c30a8444a9031e443ac542b8ace01fc100878f067650aca4055e58db204bc3cc82f106c621643f488a9121e056426283cd0e19578e2a38b5eabc31ce40be8316a8831e4c3939440a4cb16042ab86b724ca4d6c38455df8f421c72aeed3af0c01576ea74933ea7d3078c9f455d98f464f82acfc039045520ce028841f2b3d16c61418833047511e62d88478abaf1dfc34455d58a1e16a2ae9c6170c91574630a840eab9f188420855cd86da03a402687a8ab9715cc0b9857cab9315cc2be95c782e614faae2c5190dd61442ae1c5eb006a08aa1fbc0510c160fdaae0c5e9079a00dc1cf423b8c1a095411d55bf8bd652daadec5e9079a180aaddd29f0f590fde21083f6ab73109c1bf55b780ce01a418b54ef8dee53baadac3e7076d56ce3cc835f1d1e1c22ad8c0970c8d56bea2a95618f762152a59c203290152961688e64a6f3176c3674ee58bb63b5621c8e958c2a1922748c32316f53a3e42f89169ceb0a0c41c88049cdb1e6472ec709122e217c1b14e4f8f320d8a720c423122138360148dff81e604726fdc5b91be3171436347bd8f7a21b26dcc32f19c50a663d487dc846b0d541ab8235052f0a5c14c8907801218a62dd8226846b395c6dc82b9046a381c72095610c521d2473646298c521d246fd46298c521d2473c46298542385410d85eb0e0218a434687491ce918a625883670d822404483890311aa21ac3d792d90c5217fa6dcc7e11d9508d63f082351d951f861aa83571d2908d67038e412ac20d543ba87830d5636e411a8e0d1be23b5401384b101ce1a3473282b31bfe0ae473d87170fc23b926ffc35506ae52cc14c42359c0e390411a8dff1ba9381e1aa8357057e52926ffc3551bfe0ae41a34dff83d207bc6ec81bd0d560d543ba87831bde1c5c5d6c701166508d6aa985df2ac2533c7158dff1bf2397401384b10d1a039c1b38e150436398c6d985eb123e00d443192970f52235411a822a8fc31c045d686c10fc204526ffd54f05423afc3808dff1c0e36ac346849900420f4c9bc4dff829236f26dcce910bbe533c6ff8e4f029236e2720ce410ba217647474e4186aa0d5c72085d31dce3a5634e82c10531390613d8e4105823a52ad6c0090026027aad5c60d0c7556a6006809eab4f002400980a2ab4b0ba41788caeab4713141c98466aafb16ecabe55a18e021b02acfc51d07f15676024933d0c01566e46f8600aa831e1c3ba9540ab3317a4300489991320fda40cc8190f9a5532acbc69b267d56561728a72ab271a6c2e5559199520ba4685558f80420e0498b8048ab1b03946fc558b90ca1ebc1749028ab130ba41788b8eab0f178c1658226ab0b16fc3245583912222aaac0c12f29da55fe9668156aafb1714324557b8bb61b1aabcc8f10d8155de6218e56aaa3001400781209c830d541ab8e952aa23902044c04f011155d63108069049d55cea418602aae3332417282e91a3155be2c380b303c155b637d8518873b17a41ce556b80a2022aab4c5e125ad559e1978ba098170ba46055565887e21baab1c69b0d8d55861aa83572abf03f4353829eaabb00b4437438d887e0e32aadcd3b05d232d2aacc8f30d01555e1aa83592a9155563ba87830e2d2e7e5df82e5173d554e1aa8359288d554634e8298aa9f177c99648ef91de022aaa6c04f01152c3e5888323161d552e1aa8346aa93017412355478bba10ec1c45545879a17a401b83a0aa870f142f49028aa831a24a9fc35904f154f62639340aa7703cc0904c45988a0b9462e55398d1e1b02a9bd28f2a0154d632a867ea9fb13c4a7e5533866a0d6aa98c34f0e522362a97c79d281f0834a07552d90be24b2a31c47f09b91a9635294628eab1ca43aa552b8f4a4f82a94c76f09b5549e36c84ed0e0d549632a8680aa47085c2d4552181665192a8fc12f0989) (ReplayFast.packedGroup 6 0x26762df82489067176cb254785a9da229448547818bb64cac2e2864288f3147423c88328ee717940198c4a8e870f041c745fda52e1efa2c5c029024115e601a85758c06201c11544bd80ba092a1c6c503192d0a8e2ee802d071907de016838e81bf381406f87430b12162c0db85790e86037c0db85890b1615d4761874301be07dcafc87730f02105421e82a31d56582c38b84bd0bfa399c76b8ee90e02126439f837a897b3b0c06f874303ee0a8c3c287730d1210f421b84152bf21e0438b85fd097a3ac43468ece8bfb3b0c2c6858f0bce17a49a495b51d3512f67558ecf06ce57e425e8e5b1d623a8438084990c160dec43188d50c66267225ec3672bf212f424c8e5f1d4629642fe860b290512f61b3837b10c621943d785fd0e02394c51f8dc6854710f474341f78b9e174cb178e9281bf1d0c06f8dcd1d8607dc3b987811bae0b7c6e782a30e2e37dc25e87011bbe0a8c6fb95f91bce00bc6268cd105a2374c07882bf024610ac0dc82b11bb5313624c848f1bba37a42f28c4b87ba0e3a151d5f91bce16342c582cb1c2649fc6ed8dd305460b446268c4b08da312225ecdd71d8657e46f387730f021c5c6fb87011b7612f46d74dc78c1623526ddd5f91bce16346c7848f1b5f4d246f44867841e4a423a1c8670e86037c6d78deb1be61d1cb058df69b5f00bcac388ed1b5e3ba4771874d1cfd36be6d787470e9637cc4768e7c9b5f37ac77087491cee23b616288ec924303c415f9413299d23b60da834a90cf38243a18e0f10ce1d1c70848678e86383c06f8dcd1c125864163874d1bf91f3e13892ca8e87037c70287cf05961d0a3e7cebd2bde39cc3a58ece8e87553c6f2423981d61a5473a40df81be588c11c95eb08623814b268e2f0b16163c30a8413009657ac21884152c7e3b0c75e8e872bde39ac739886d0f9e1d0a409c013000e04723a1c251031e022a11cc2391c0915fe2af8d9084733b0c76380df1b7608e474396230afe109c01285cf2c8e09540278427004a36ba2bfc57f2c1638ea39fd3af205115fe2c4858b0e9215dc0dc8e22847336ecb1182390afe38d471283672bf238c4249892110ca1ebc3a396231d86219c814954307825854713457f9b763b0cafc857f2c9e3b0c6dd95f90afe219c2e7873f0e861a2cb058ed909261a544098e4b05ea03c415f829c90cf3b0c2f5960b1c391d0e213802506ce183412a821d0b6a23543e588632a9a1594490473fac163b8a2bfc60d043a173c2bf83670e8e386476984990d1a4d84490457f8e8e3a3211ccdbb1d86371cb0582391d1a1d1c74b42398df6588c1f49651047238ec3808e208473109c01282551c6638a43068255009e109c01285cf0b1215fc2c5858f1c360dfc3a1873f0daa218c436886725521f3c476823b04725534044863b069e154c2af80ad0cea35fca1a94649c531bec7719651059638a2719c255084e0094afc86fb0e8e3b4cb28868d1c35371e7618dc70dfe1d1c76d4dc7ac463b0c6e38e331d163b7c12a8025084e0b2c71483c1078a585474e4e298df6386c34586c89b8f3b0c3828e611d86588cb058dc69c37183410e85cf06ce0dfc431886711aa23b42fa863a9b8f10a42e78e971c7600941e7837f04aa21b43e7954d0302371a6ddd60b2bf2588c6dd82a1058a0afc70d87491ce5386e71d8ed91cfe392c34a80eb0b61371e2c4858b0aa653c45fa4daf8b12162c6d7483fac8a21923bdc3d31211037eaf98e050ef620fc06f45b185ee16c26d7c86d0f9e371a06fcdaf01bd371eb2b808a9b5f00bc2c4858b0aee06e473987492b0e3b3a06fc0df003a371a06fcdc71d5238a4761805106d6037a314c6290535037e728802f1cce386c10d812101be03c43db8e49101e36ba735c5d32c8d394601a8e1a9c530b2c7338ec30ee61e0477487170e023ba4afc8ed726923b742478bec907f1dec41f8ec69c2f0f4cac5483f84ae381441f8e731b970b146ddc5e528b920fe70295f30ef6095c036883e9b6f2d9403e8ade907f16242c58e73088e58923bdce052be658b4714964d1d8658b4b2d95f90ef607c43c08dbb005e57bc2ef95f12b0e533c1508ea50d520c54431886910ca4a5c47887af107e39ac7258e1d1b9636be16895be907f1dcc3c087171d8658b4b2d95f9107e4d2475b483f9d8620fc6d783d3205216bc2f586c10932385a6d7cdb704a236ba41fcec30f0a16343c0858f0c2e20fc12685e70be6003430183c10771390e2f586009c2716242c595f49b7758b4afc8e8106d6014474485df299e390c7288e131b76087c0758837006a1eda714d5f31c0a58b4761964d1c52596e2e985d12c9f582c74b564d804a00746dd4e29abe63814b27962d2bf25934431882f1ca238a420d8ea09c5357cc702964d10da1f3cb27877b0b1207c42c595ef062a38a4b2bc1810aed397e76c87011cbd38a6045954d0096014471496558c2e0932728ce891c8603ac34a95f10542394414082d11c2559362c4858b2c9a10542b9564dac5a3b0c743964786fe3aae1e98dc09d4b591c7528ea309323aaa752cec30ee616242c6878108363a941bf871507821442b23d6291d413a9620d964706fe5944752564788360f3c1bf5635ac6a022a768c2110f3e0d8c979936c9d4b3a2c7528edf1da21264b14480190020352239c7a908e62352af9ce052bf23ac4b268ebd2be6)))) (q (q (ReplayFast.packedGroup 6 0x4b4b1853bb816604c49dd54098ea650240ca569b8d7e10aab4cc72905f931b66368754a7770e5437293baad2f0cd49a65695a2c6454c1e29144ad270bc41778b7aad230cec58053c38f3e08242ad93c329c55a3e0868198ac0358040455657acae1c22abfd57f0e111d6631c8567033250243ac568d8f2e166ab45c07f15e94d969b28594ad13004c00780c6ad0f14242d45685850a4b72b41d0fb07a643c26e3c10b0682392c2af88cb11921fa43f9815503a2371ab40c1ff0f1a157c281948198da5202b3fc131098559eeb3f967b163159fe085810d192559f635b8eb6acf704445b15317acf64c5c576567b821604345c15679a03a1c048105677a952376ab3acef7203a0f4c7ff56738ee21dfc38b47c18f82567ab38c7910aae165a9ddd3bb08b559be23684c2acdb1d749d5566bacd6359427d8d9aacd7141427e8d50a91f523c6b085051b4d336e17882e519b559a637284c4accf157c19d934caccb142471443db86f20f6ab31c12d072a1b9426288ab115e22443f793b7039a0562b2ec505025e5972712c12d1c491eb6024871f0f59598629e853702ee4cfab2fd3b11be559761ca965b8db21312b2bc905121959463cd859aac9f1e6c2c942d590820b527d4c1d708b53d7e7d48f5eac9b0d6ca1f8842ac8f13ac6c65645806e4d14acc563fa57e04f2b17c6db05d21c325ccc6db173158a627b850317d9589607c81fa8b1f02ec2c7527785d60b945bb458f80b6017c2c794a308c53f7693b8fe71fb610647ee56238e9a1d248bc473d8e7a23621d1c5ed074558760be8175090d4b360ac92cd0e11585609d82deac27142c38e55f989f21adc38755f58a025402af9cf9323ea0f1c90855eb85ca2e7227fc20f09fe166c94780ceab3f17b4acf55e583ca136aa27c1e5259143ce87890f3078e3c92092c50502490f2e1e5920297e7513c5f9430581f20c12af1c20306760d6aa46c8b910ad066e0b1948d108506660cc81c9033557760e88194abb724743a855a190823892ac5c53f0aed36866d384eb1b41561e67e82f11a89560668482e5198155be1778d3aaa8745ec7a283d3229d50961049424aa1f10f41c5543580b650d2a86c6331add1ece23687b29f133e246cd84f71b4d541669c84f71a55539e0be8318a9bb3a3c1af52cf8db64b3c75154d7806a4a42a6ac5eb2b86201e403860099a704bc0968cd29f13140c27e8d969ed71b6c7134f5f9f123dac7af4f739ee63e541e28f64a94700f426683bc860b0c1414e548f8a02140c6b254838416520aa11c12d2845520e28186db025a1e5c2cd88cb28cf1fa4420890f28cd51e600f8edca8cf38940ab82ad0e11425e8318e05212d5196403822ca8c71e5c10585030b355156002961ca89f140c2788bee97e72fec2758bf2a86b068c04d47c1901e21d43e0542988421162a0dc4f127e54d261089348a82b016c0d180a290ef229443b5413979e0bc45d7541197da0bc45da53c58ee21dfc3628716a75b18c45bf5381a702166a9d5c39509891cae39583f8a75306ec05051c9879a0f4c8e4534da6da4bcc43053498f3e516c4305345a67a012292ec70124b94cae5c186b917d94c9e009809aa62f044457d52a98db61c32948c02125214a969b092d8a523012498b8908a4ff05c418a5265886e4c2233cc8f90cf1460e435877aa1230cd41948ba09eb3017404f4ee9974a3b8e1918bb09dc30c5ca6d817901453b7e01083d31dbb00d4ae185fd8bfa012276dc21303793b6634780e505053b5eaee837e9da71ef4ae14ecf81ca3132763c90b0e113b0e032824a84730db411c4ebda68a576a75bc4f12b013ac610394289c5f1bbc7174eab8ba256826e6c5431b993aa627695e49c4f1e347134ea5841254120adc50102b53a8e10394d49d430cb49d54e9d842a4eb274dc20d2821072e27481ca9d2f0d649524d9f89fa367a3d9c4e90f653a4e2ed86429d1b0094b144e8b804a584a744c3532add3a1e28194e69d0302cca33452982d614a273fc20d28a139f61a1941a9cef083c9e24e758a9e4ea2739c13705bd39ae37794629ccf0cbca874e61842a537272fc56f29ad394e10194549ca30854a3c4e4b840a513a497c737125d247e1b3891e90c31e7c4304e4981764c9a71dc5e90bd642f271ac3471c670d2c0b883188ef7174c3bd4e318a561042091c02f03720b140914e2f8b92192c00c83ad09b5328e2a18ca29c531bdca514e2789ea4992712c6db05a5388e2b68ca09c4305cc29d4e1d842a168a23dc73108f5386e01e83b89c3307ac0f281be88f705cc23d856f0a75384e30c84129c2300ec0fd4e0f815e115a702c4ab096242426fece0f1bfa38141e691da9bfb37f47ad4e0f9c1e37f47ac4e0f9c0a4702704c5eb045538161e983c7240537f67be83c51ecd37de352829c8b1f163c05d81fa9be708240ab4deb9bd6108c20c919e9bd7462420e91829bd337a4086810b18c537a658881111675367e27b84e51b3d379e32980af10ba216c3ec889311f2505406a4de58cce172a6efc56b07fa523c2d381e303ce14f43bc8810926b1e7c49a4ddd8c661e3c33f4ddb815e194c22d4dd780ce14c42084dd380ba09326e7c213012e4c6a6e6c4e112624dec2ca4dc7840a06526ddc20f2a1936be42f92f0992f17949a64c4d8d1e0a023d9c79704161ecca7e4c4b863606f252cd5e316c1) (q (ReplayFast.packedGroup 6 0x4cea822d041209a12648224f319e6212c424d916c9e63454424e91469e2f1a343478f309e1f5d047848f0f09323c5aba0d7410962126c7c357419eca12747ae4d5589ca3552b98d1451e7a0f4c8b15683ad063c92991cf4d234e0f4c8c24f9d9f3a3bda906d1eb241a4964b988f8aa17b009c25893228d4f1a9cbb74b29806e00d485e432b96522cd45d7832b19b93566ba08d58af6b131c288573384125ccab01c79b2c0552a6a5495208a9315246b54b2996520cdc1908ba296532bd418f8b28af67088400c57b185d232b2bd7c2e92de92c961788b24af4b1e6cbd257ada80e08c4426c84d10565832b8ac20905e25e62a82d7152a095cce1059732a1fb13dc5a8501fa03e46a412890fcaf570c8419b8ba4af530cac66f57a788da48d2bc4d4e909052cc6bc48b03063e2cc2bd2c63527655e8e118960caf4317ec340579f842e03726acd7431aa613946ac51d385e2474abadd7012eb55e76841849920c15cc601b9730af37088c32257998f3a0d8ab80c2f12e014e869d0867c99af0b9466b5797a8b64bc2bcac3c720155e4e3cd93b2af230844bc7c79f0b364bcca5f578d829640fa6c7c4eb1b1d5e2e1fe84628cf71e7433d93b527a95e2619b8321175539763cc86db05ca3972bc3c08f012a4a32679c1e503e60372617ccf3046230babc2c79d0cfd5e0e1b8836f07bd2cbe191833b165d4f8e2a893e2a93f1c9c0b185530a4d2c961728b24a3a70b9466c4ca785ca329a8e8c41b22ad3ff620c84b289eb1adc27a8557293d24ae7fe91d1125610a421291d2a7c71e4c191852927c61d52b2cd65910b95e062828ea2aeff0d04545577d807208b29ecc56527b14bd63c6850325e954ce9a985caa9db15b49f65133a26244fc20c913285db1ae43c6820d05da54cc747ce8f29d95dee10481ff14c15de68b186ff22cd5dde8af923f0e0248eabbac8cd0b355dce108859a8feb24143a740cf8fea033abb8c1af04315dbe07e8486aedb5db417582ef15795db621582f115155c7e142971f06295796af292c8874700e41d14aa7954e0bc41748a9c954f2af41728aa6aed70cd419d8a5eaed3078c2d357678f321e5455d571d842a4b22743ce872e3a141427e8d4eaecb475c91e841924315d8e1d4803eaec30bbc62e573d9ef25cf48af575f85121aa2baed16720860ad489a575b94120b944f04c6d8abe31b2bacc51922bd5d5e3cc835eaeab2cf41978ce49b43368428184f11b395d4e26383e0aea317bc1df574f874a144aba6c0bb08c55d2e05b803eaab7336caad50bf806e00d485f57499ef247fc1e6923aae8f34241788d64a9f739cca7d5745ae8a0f3c1ea8f48ae8b462c1e88f54a30f46c48c383d31ea15d0e27e84f11a955d06277850509f6363ab9fcf7923ae0f4c91d573d829241dab9dc01305395b763cd96dcaadf55bc63557398bde0edab9bc00d000a4a3401f5735967e0cbc6735073a0e641f420c905a907720ec42b4cbd825e04b465e470fab121c3ab99c1ff16795cc62e99290ae5f175c94846718b8619c2b96c619081d483e90783c723dd1b2634e86c8ae57016c02c81faae5300ec1dd4fa98db20e547d484c4ae4f186c125572580ca07eab91c2b906315c860ce80a2ae3f07ac16e571d9d0e366427d8d62ae370f4c77d57198052028c009811cae2f2c4435d8b3aae2b140c27e8d26ae130ba4b84571185e25c42b89c16b1d115c4627e95dca78f157c9e3570f8c360922b86c8ad10b95b0609786d909fa0bbcb60570b87d6487ab84c78d03fe13f408688518d6e5bd217dc20502c2594442882faae0f0ba41788cb4ae0b00ac965527f868a0a3493f5703851a1aa2a33c12d0db6519ab80c2e9139d41a62369068adff081c02396f8adfb0b845c756fb91262172b7cc395025e13eca0f888f0fd221e4454815507ae126c26056f7872a166ca54941eadb712748ae56978aae5a5ab6bc78d0d6e5b6a397c5870a521cbcb6b55dd821a082419d856506b6216442e87e90fee5772b7ac12d0db655fab79c2eb08555bc60f284d8addf058474456ed86ea0dc4a778994a7370a349cd4ec386263b0c18a55a18f22042c2af96dc8ff756843fd56e7adce0b72a04c565281158a6b76962917f55bb627e962917d15bae086837920b519c62e38670add3143ca8356e783d60c62b72c46b29f95b8e1058e26adc318443215583ab064edab6fc171068a0a1418a56dd83fe165c46588c90fd21fccaeed5dd02ad5b6ea988729065e24743a956d98b0a39d439396d7917224a2a45ce67065e0584a4556d581664eda6f2c66b1bc95b4e1468314ada30cec58156cf8f1a1adc38456cd8ab204342ca937fa6fe0552b65c00b002a028ab64c57127c15b1e1a08af2ad8b5b145e784fb17d95b1628284fd17895b0e8b89149084e3f82b60c1110d7655fa38fc01f11ae1c7c02456bf80520472404c80905055af614482daad771dc43bf86c30e2d135626c84d502720eeab5ccbaf05ca2e42ac4c37506e213525cfd589173d5ade286871cad6b267c2e549999332172ab59c1a501455ac617392a8ad5f1cbc0b58526ad5b14045f4470f8c96136a385c70f0eba1c2ab55c46d23f95aa60b98486a6cb1e449b256a786461ca4b52c6b70ea55a8e06381faa6cb156c2c944f389e608142ac9364ad434cfc29f569f841615542589630911b2234740569d8416) (ReplayFast.packedGroup 6 0x37ae6f591a8b17310541b798ad2601613e075984e907320e447358b7a3b6109c92358b599560b8462f4851aeb627ec5138a1d13a608243c68850ac7f58fc0fd51d19fbe47448a257fb888a5fec22658b386720c8c5d25169a29245a424d9046b16348f490c8421203162be318863917f962b62e385bd0c8162ae5d882f117b558961ab81332c4a62a637682dc850f0a1c16c58a7a8e606f2115d5bb04554eee011818901154dde32e93ba8aeb00e42ba4eab86f64ddc755581b8bd60b4430188df252e20bc1168001050137c60198df0a677086c99d540d8f2618ccc0d940ca9031e44a4052f78bba4bda979d80d25e65e62c52c173042a15b40e058a38a9a24c2c50c04702a9627e45c88a6b13b0d643368788b1370af496e417782f605da493c9270ea162661608314b0eb6214c3a853cb12f085c2d14cb185e20ba465857578ea650fcbab588d88c262344085895921e5b3ac49c17d0e720c52493c92710be4a12c48c6eb0a1a4c0ac47ccd71a6d61d61b985db30e9604e3b8876f302505de0bb8018b11b07b422f853ea59f0ba496756f1afae1bacb78435fa8fa0d7ac45c3a70cd6119ac44c46108c61dfc0f984dcb10f025c22253c982fa4f22c42c7310e6a172ac41c6631021620605d8466b0ff00c41c7587d8b0e160c6bb587b8572089ac3cc02b013561de3d185a0b0eb18542e5587390e20e72c38c02507ea21f41bf460f8d0a1e221fdc2bf2c21015e2c3858300ae183c1fd586f85663aaac36c7a10d1161ae3758714b0d3003c08e58678872619602f809eb0c7131c24043f58b0e160c1fa5861830237fa23ac5830b0a1a3423a585f801e4cfac2ec5830b0a12643468911273211d2c2dc05900be20421f9c5870b06182c1f9439d8b0e16141ce43f580a20fd2c2cc18b0ad1615e21f80a0aa670dbc1c29532b0ab1e942d058538f4a4c4ac28c0310bba10c4437584f8d2a0a021fcc60b07f1613600e80489c2f17ac4318e17252e52dac25c0330bca089a9abd651111213123fdc66326ae5302070c0e301c203943fd584986ae1bb43c452cf8a0a4b3ac23c5052c5d573e03495ceb08b1bac38b568b81025a2ac21c6b9179d52c618494b0b0835a6c63986b91aa560feb4d8a450d722722b4dc6b72d3560f6351869f0f1160ee37787890d461372c1ccc7d0d7235c2c1bd2ad2b314a1e9438300b06b1a6434b87889d1f08343cc8e8f06c560ce100834300fa065ac18c5e30d9d60be393854d0e9d60b6106982b86724a12c14c11702324dba17ed4c505f9609e106831f2509099e0598266af2f1e7cbcb582590ba233ca8058238ece1c32c10c79d2f2f0844bcb581f8dd21b9c2e5581d86c6075c42c87e929693a8e10682e518b63a8ac0dc7650ea15716ae28716b033185c6e9415f841a057a8b9d16922e612648a458178db213c438658158dd6604e1d2930303e6119a0afc15f01a9604609786d90f320d8c42c87e91152243c6f994fd093a1c22b2dc12f09e2596ac07c2792feb031433797f4a96b081ca5a53b1a7625e62c06c79b2a01602e1d294d0b0131d9c34052f185e24bc2290c65d06a6160c42c885d10aa22a474488d90a42130ac03c6eb09b560161639618b0070d14a6d58018f46143c2d057fd8b7e1714bfe57ff823202640e257fd890e003c1dd57fb8c2a104abfcc3b72e725fde2f88788984b194c32a8c249be317941c744ed89da37c2bfad2bb2fe747a413757f180760ee2671c329066a338abf7c20d25095fb6106879d1bce4a12bd0c7952f41494e2a6846d24a537c632987950bf61a0447b88fd115237c2bf5c0af1f53057c0694df191263ea262bc5db1be2190a5d3c37306de171c2de864308850c9634d8480863b0c9462b8b83063a2e9a62bc331063e315a192cbb5064a318abf4c5711c395f9ebf38b7d066a2ebabf3c33f06723172bf2c6532f755f8e36c84ed27554fd69fa80d6afc302bca97498b93160062befc5b70b7e190a748c3b7077a00ec4084b799d222de2beec201068601f40cd57db80620e2abecc61d081553263098642904f0c7c118879d0caa209c13281cd03a65322413c827104a212c42a830103924f52bebc7a3259150363ce940d06b95d560f581f300d52cbe5979754afab45141e791628397150c0e54e0d836e3832bbdc2072ef51b2616086c882370afc08d56bd8de25af2be9c6ed2c2938961748e24a7371ce49cd541f8cba507ab74c7a32dd149fe399927eaa331bdcb0a4e6b826a39aa72fc7351cbd11ce1b68472a923161ca4844e989d25462094c12d0251580eb019650afa345947ef842722895f3e12a90deaf9b4b6c1bd537f84164dfaa79c4251fbd367e0db97189b1f367ca798d8f1b315ab6b568bc4af972fa42758be4a77310dc9dc57c9949629442368a42af571864205520397625eac57b43c3878647041e491da87870f3c1e192029c530e9471457c7a5424784253848d210d591eb238d96af8b47a422257c382b24ec41ad500f882e403a7f8cff109323fe2be0cd0f066e2d42bdfc217263559263cd96492c9d591e27b9646a7471e6c9d1867ea76b4ed4bcc57bd89de13ec5f25631841658c28c3d745230d5eee9da93d49deb3bd41e28efea4270f4c1e392129d53082475453b5a76a5e12bdcc4910946494abdbc4a90942123c841576f976a2bec1908ba6ae8300d42fe533b8072))) (q (ReplayFast.packedGroup 6 0x10843aa488d940627ec2b3994b134e0fac44688fab2f327ec0c0836f06e65b2eb659300b2ef0dc41b9922ab2eb5d344fe597393f60dbc1b9944513e9652e138994ab2e3083c9d1596f93ba53bc524596da9de274a4a8c94329de254249dc94f0ab2150c49d8deb12a565aecb58a570f36296acb5c7950f2e2952cb4c4192435659e4b294ef12e965963299792918323042b2855f147923064b9855712f11fe646087f927b15016a02996380fe638acb0c6eb2b11657e2de85c70c921a22caec37106ea1b6c36c995b939e53bc50059599bd6280acabc56f140627fc35b982eb2ab095ca3d594b84e6652a3abc56b14061c9c64e896902c627fc2a0801706de002c312844113120d0c03e98330fe21fdc45b89250a4e1d5c08e849d09323e82a04cc9d002a0dbc005837301361112089c1130d7e5022ca9c56d1bd5652e4a3994b06de0dc41f0804713e9652ea9789fd140e194c4a380af32956546375850b2b11652e10380d50fb223f46ee89888eab0cbc3aa59458ade37aac99c6310cfd54be337952eac67278c39393c9140554be1b88373018a11a28e3c1eb03ca07028c4d769293537ae0b9949a92570f348e3444b92e624ac51e8ca11bd6112a4e4c77908d1112e225836f06e61114c56492b9bd627240b98a372312253c1b78373088a24aaa5cc37106e619343298469145124ae4c98a1d0a8a020480d444b86de0dcc225892b143946264c98deb139205cc51b817113d627fc1b78373279626cc13a84450b7a171c1b78373326628726f5c9c902e628dc0b889eb03da37ac51e89ff2312253c04b8a1d1326151418f91a4a3131e7c036918913260c7ca07522b8cc611826f5c9c902e227ac2de85c7245654ac04b8a1d132619144ff836f06e60c7c6f5522b939201b40b889eb03da253c4ff91891942290c191952ea3130dc41b980ad015e65124e4c9ff2c6628f44e4994f14392726a4d8a37139258cc51e99510f2608241a6994d00da160c1b983750aa246244a78ca1148618c4a2b9251245626cc28f83eb297228a4337994ab2a3653c65098acb29f32745d359438a0613acca18a450dd628d2ca6c37106ea04b40979946b2970dc41b980a708d228a405783eb129e025c50e594389be13acac48a34a573031495c5633ac6627fac54c27b050a38944eb5633a93628dc2a39189293628dc2a387271392084400a836f00160dcc4c9809f0672510c8dbc625088546264e485bd0b8e025c4c98a1d0c920ce431c91b69fe7151c49a49c9b2862724a4d8a3724f607140e18101042a27fc51e8ff313d6151c8c482f105ca29144eb919f850a62a28c4c37106ea58cc51a84d709be3b427f9c1c3042a28f4a4d8a3706de0dccca485471fe646248cf841b088a2872ca4c9ff063e264aca3c9d729de28d2ca2ca29257226caca1c01700160a84ca182a10b7a4cb2ca1c121038905b60b681170381650635b84fd2de950b6a1697db037d64fe31893a2b27b599c582593b864613d217ec72905f964e638987a6b26f1e2429998eeb26b1b1438d59338c8a24aac98d1d7247e12c483b592fa3be64b683f849b246d64ae19187549d4f109c20d8ea6a7f7157c10293fab253019c209592786f20f5aac9c3710756564cc8846118c22184c3c456a3ae565a8ac92c6bf09ee155ca40573596c634a4b338d9696632cc4b9a59238832455ac90c7a32e39314662882e505c231aa6cec4f71b39647e3bf87710e39102605f8408a4bb497492c4c839906647c82784a520ad647e25384a9231d64768a3848f22a1314662882eb1969646e83284a120c164661639830b22f178c16586ceb22b092c123861f0629644e16386cab16f62dc80e59118dd61362c87c02706fd643605d80b5081d11fe1b883ab026a11fac85c6490c2a4742c84c5d90ba645f2c83c68f050511fe26c847f0b95641601299038ba617ac76b58ff883248f290cd8ff2431640616582c720a563fe20d90188813102440858fd8cc65d42c7dc7a30a16541ab46c20f2d1963e634782a730351cfe1e9873f0ef563de29586a69033206411d58f5874a6202238c73706310db601b836d0f561ea42389544ad175a2c53b58f38c3a14bc20858f180d2188412558efb07a121abecc52f2fb163b617a8348b1d7178436758e98a56121a9fac20d066e01f49fa58e7a7a203429ebc32127ad639617293b4b1c7058419781968337154c0cd58e18b721714367547185ca51c2587cb0f066a0ca459358df887a4e22745c4ab1d1551a61509618a85f21744498653015e50bc057885d10b61f6447c80d329ee01b431284488b1b1634a3458dd8d4a0a7ac6dc5bb0c81636626983beb1af4afc09053618d2a4d82b20c3150e661b3a2c7c21700be11943b887870cd6163ca834683842607021efc0bb0d060e9467983df08665d320e6c5db2c81034606881cd01ad60263ca885910b6243c47c98090e1963561a8812d0ffd634e0f58314913f165c25c889f119163463c981630aa652ca9cec20d015e4e746ed56d38e665b4ac67c0850c720982c66c3a52e99632e2e983d32b1d63262db85c10d9d4e8619f93d2a37f4e849c350efa37e09548775725848e0184b9258c78dda1c72c62c5010b35517e3cd945f3019630e2968480a08b3cc48225839ad3660e2c60c6a729dd62fe17896f2b17b11b4a7e4c5b8412316ac5dc6f70a29) (q (ReplayFast.packedGroup 6 0x5400b80110016262c2e3837313ea27ec50189fd049a106487b8253233928065008f7894070a1416d82d90eee634a500d15f247627fc86349899ef25e0c4c489d093fb0dcc4fe498993c6269c4c489fb2f060dbc1b883751402280c165916902920ba4845906b0bd21cfa501c71b2eee2862500d783141d27d616382c513e927ee00a85c700160dcc20a979b04ee027c90c4989802a005c008800b2f06262c4f183731312285c4fd863513fb63fc91349fbaf0626241b890bf13c60dbc1b98a0b13fa27ec22349ff9c2e1dea4fec36f06e25cbc90649fb80da5e0c50b820713f654bcca58a0d0f3a0b94bf549fb819209e24c4c015002e004400597831316278c1b8867304ee064c4a4898905ca45bc8aa85d30ef64ebcacc4989802a002c1b984150102027c4c4902493eb223450749e386de45240c9978305ca0bc44e88a19002a005c008800b131616f42e3836f0dda577c3218a170c6647aa4e7c6ed2bbd269e2de800b044d262620c901092d3409c20d9228928f195432989ab2a5e286a49dc6550ca628cca9789bc92370dbc1b98375239e126491148fbb2a6027247ac5d704aa18ec96d8908917717b4bbe488d86de0dd48f091ed0ffb423c24d924e8fe30b1cb0581c48eaf0dc41b783e08a4f150449d451b931e02cc4bf44f386a20d4c4d144e186e20dccba644bf89be5f1a0eec20f01a5064e0ee84bf140a064c4b485410a8e65620eec4bf140a1e44ca589a709c2251c056820f0b3223343eb81dd00da034a270c4f303bb0774312836f06e6111c27044f383ba064c4b4809709c327ec31c898883bb27fc25f8a05032625a40ee8deb1406151c27987910b021fc4ca589a706a6138446e88d9119e214c48e85990b261d3c0e4848f0a4d138625f8a05032625a40ee8deb1406151c3ab8a070f221fc4369995d09c228242c988c9120a1d3c355888c83bb07742798757140e12fc50287910b02064c4b487f13296269c1a985410a36655c3a78a090d561ff446388d9111b1b4c425c7a10e2d1ff62a087f1097e28143c8851b0e9e27fc1b783750b26129424791d48a3727fc2a084f3097e28143c885810fe2652c4d38353124a247446788d90b261b4c270c4df09c2562450041dd897e28144fd8757140e064c4b481dd1bd6280c1b999772a1627f20eec4bf03ba146c2b947f9a97616620eeca033296269c0c9896906e60dd4ae3877906e211844fe865d2792278cca584bf140a27ec2ad8791134e262419681dc8eaf12fc502994b134e0dc41b983750ce61fe42a087572e9a27f43fe89fb315a5c2c501898927923a844f147fd897e28143fc85413296269c32a8791032625a43f8856f140627fc33f93a32c9223f447a81c910a62414a3747f98ce612fc502819312d237ac50185470eae0dbc1b99243310e62b23abd94b134e1954cb88946897f064c4b484bf0eab15c4ca744bf897e064c4b49953140627ec3aa8a07315a18c43ab8a070f1e652c4d3836f06e20dcc980974d00da51dc4a34757b15a27ec1b9970b13f91d560c9896913fe27ecca98a03042a17242de837306ea65dc4fe83eb32e65a1caea8a0114121b1c23686b7244912fe0c9896932a6280c10a81c9097e27ec2a889ff0eaa65dc4fe83eb27ca65cc45d96872baa22a450098bd14111d560c98969097e27fc4fd995314060dc41b98375140e62b4318970b13fa6224bd38a00897f0dbc1b98571040e621c4a341938fe2652c4d383530eaa064c504995d0f1a13cc3ab8a05097e1fe4494884b289626223fcc5830b0e280c6ef89fc897f07fc3f8837506e6278c9e48a0302c6064c504878d32ba652c4d3835309e6160c49684bf0ffe1fe450096d913fd1fe61b8837529de04b44e747f186e60dd439496328eaf13cc0c98a090f1a6574ca589a706a60dcc1ba8581040a157c2818597118e233c46e95312c6513ceca589a706e20dcc326865d08c227f225fd94b134e0dc41b980ad016665d44a34193832628142af82050f220dcc1ba89ff097e4f244f18161065e13cc50084e10b2e23243f993d889e70dd41b993c913c6058437595890a1a043427989f4897f27fc0c98a050abe08140c0801706de002c1b88375140615dc25f8a0129de1bac4e79589023a04b426f850d021a41b483089f5078e5b3225fc55f040a1e442708e7526f6165a0c9c7553296269c1b883730326281cca88a0113fe1d5c50184bf1cea251c45e96e9112227d4ba696d513f91d5e3d1856b231112fe0b185830402652c4d380ad0caa1e3c3aa841506a60dc41b983751cea11b4b6c88bd11721fe43fe882b11220cbc25f93251bb647ec1a1891a83271d54ca589a706a60dbc1b8837306ea65dc4fe8587016607fc4468947281215042b587571406111c4ff816300da04340c987f1116e1eec73a812d32b52236cbb89fd0302005c005837106ea54aca9196e90ad6142c4fa89ff023a280c500810d072a41a23aac9fb0eaa23ec4a3888d280a2822446d979315a65dc4fe888d13fe0dd41b993c913c6652c4d3865d0b0e27ec2b3995d2dad50164ff8181002e0dbc00596e913ea0474b7548fb86ea0dcccbc98ad32ee27f444693c913c6652c4d380b313f6159c100807f28091d56cbc98ad06e20dcc9158a05040a1e444fd85673296269c1b9837513fa166446388c911161fcc4828e812a42280c9e489e331c6) (ReplayFast.packedGroup 6 0x66c3c687290b9216f4363834f06e61adc0e58a4926ce293cc51846d10a6489490488dd08a24184517997714a9072e0cd86b706e20dd4a7782cf0f1a1ca40e58a4702d6265419684f50ea6084448e994b109250ec8b441cba44e066c0e58a45065a265a522c1cb0db21adc3c6872909ea1d4c1078211123a254cca5953109c226dc32e8a2c90c30b9c430432f83020dcc1ba832f0a8223042a98565146e526c29b81e30eda169a197ca4512b60cbc0cd878d0e5205841a78993149a26cca97994b1452488c502858710aa253c46c80b9297209d45214a4db29a07fc0b0944b109e1fdc7449833145213844a74a45865e066c0c085c90b7a1b1c17a801706de002c1ba86b7023a0d249a84a3383024832513c7950bf64b3a50cc2092f31256e0cd837106ea256a4f9c37106e61934329846112e126f67ff9025202d251e3ca837106ea251c46e86d90db626eecb68a1e8a8b150c2a28a1c933f11b4b3f495b8db21b6cca3493b8db6274a47dc6530cba26ea2aac37106ea1b6436d90f68337135c0cd8a5711f6289c4ad8a5b148a1554b2788cd11f224eccb5993292b7066c52b8a4511f6289c2aa84d706e60dd44ad8a53279227cc3c89365119224144cf992b0325267e47d8a270b9216f42e385c30c725ad24adc19b14ae23ec513837112b639245198a450aaa135c0c9936d118e222c74094ba92b7256c4cf819b14ae23ec5138a450aaa135c1078595119a1f5c0409451137a54bca3d8a3293c30dcc1ba853f2b9614da4bed2ad2b7923ee0cd897d11f665ac52d893b119a23e433f88fb14b618cc4cfc5c90b7a171c2e196b488e708442a197992f0a51ec0578ddb2956581406a85e907de0fc42e7801d079a00dc301873f11be052423984b492fb066c52b8a4512fa294c2a188fb32d6135c2c9497d933e65144be499f8336295c1ba8373279227cc47d996b09ae0dbc4f048fb8336295c26b836f06e60dd447d93c913e61e444cf856f12fa2786102832f02c231b49e386251431267e0cd8a5711f61e441ba8373279227cc26b836f1bd625f4102832f236e31b247dc19311f6066c52b8a4514a6150c26b836f06e6267c8db89e0943301b422348fb8336291452984d70b9216f41ba86c70aee286447d8a4d08da144c9174a198336295c522854309ae0dbc1b98097088e18944cf819313c31e4419c936d2722210a47dc37106ea53bc4f0819b14ae29142a184d712b623ec50c888d246e066c52286b10d7e14641b78375078241d485e91d49433066c52b89e109ae0404bad969c91f765dc519819b14ae36ec464890511a6083c05787270f2229142a1858106de0dcc47d81b7088e18943a78499239a147cc6a48fb948a0dbc47d849d0936477a47dca4506de53120cdc5c90b7a1b1c0cd88fb144e32744be8a45002e0dbc005811d021a2864a62d05b263f126483f4a1986ea41d247dc19b32ee28cc522837306ea23eca9194c506f228642848a4d263e654c52983eb08da485a98fc19b148a53141bc8a1912fa07fc47d952b082a0dcc1ba857b279227cc1978161263d5316a628a5332a6483298fc19b32ee28cc13a89bd01660d4ca918587148a1424526931f27b153160cd997714660dbc1b983eb239923ee0cd99771466105400a800b06e60dd4a8594c5242e0fac20d8a5311f6405aa85c19b32ee28cc4ad8415002a0dbc0058373239a0fac529995312fa027403f8ffea98b066c52285c9002e16f400583790932126c50c97830a1229342368a531c461b1c96dc11d20fd409624c90208337066c5138a5b148a3e3e2e485bd06de0dd431886c7315a492c8ee84992469066e7c78415204a267c1a18f8f0ad6294c96d8415204a296c2de85c706de0dcc4cf86430c66111c03681ff0335494631294429f1f2e9c2e485bd0d8e289c52d8a4506de0dd4c5685610c6249448f8849924c13db67b08f6d078a3e3aa5dc275137952ce4e8804712854e06105938088af231c44588cb11525f8c1ca81d708ad51be1a783531349517e05780ad12e254bc4b1545b93ca011c4a2544f841e517a835c37306ea2364a98872720d550260978df2a80b083c9c753af8f226094c16436184221e44a2d8360a6f71974b7b536786e20dd436c86db32dd4b6e3c7878d14b5489e2c28583148d488e17895e2a41b10542de85c706de0dcc32496caa3f70a1416651cf865e4d9a8cec37106ea2754a778a2a92a30dc41ba8950a313059c9cb516d8db63894c838708a2d30dc41ba89a329de26d28aac37106ea1b6436d9966a1ef291ca7789da8feb1fd446450bf86766342246d91d094a12348b6508f8f26057a845c34d06a6652c4dc506d872a507a835ca4f279227ba830c6530caa28bca9789b889af418426b506986e662e2830d06109ca13bc507506189be5e0a26bc4d7146a137c27d9783142140964be8571144d404626f99209ef30ce44c944d79ef2137ccb0837106ea135cac481e50ede40449648a56a02313dcca14f798a063de427e8a3c9ef3137cac4876f06e20dd4a2784d69ceb195451841958406058c0ca4a098e4e1e4c3a94a07a98a399a502c07d296507c60f8878894031bb416d49fb85a227ecc2749fdb29626ca4fdc831253e22ea4fac1710621033e0cc8201019d1906cbb864092d30dbc1b9896923d9278e27089c693130dbc1b88f5f13c6269c4c497831402))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbe35a86ad254919061a6835313f9152e04e8ba7143514a604e81c906e60dd4294454586e20dcc1ba84bb31124674b8489708a5315bc9e489e688971b6c52941cb8f2e164a04ec09d039617242de837308961b1c910444b86de0dcc1ba91cd0932485a1a7c373244102760e5819b0b92005c2de836f00160dd4294809d32a61b1c35b91df246e126c96d409d8a520d3c0e58415033617242de86c70d6e112c00a800b0a8a54ac650809c8a8b0dbc1ba857b036e64ba225c36f0a8a112a294c1cb0ac2066c0e4837506e6152c9e489ef0f2e135c0e584150b9216f41b786c713c21c8435b852923bd170e36d82e70e11155623692368a97066c1a799770aaa072c2a585c307d61ecc8ce45c389ae0dc41ba89db29de296a2aaca4f07d628ba2a5c19b05d21b6c1a786730396072426b836f06e20dd43cb859329065a7446581071082243c4c4916d2c5e1c2428c88310ba2127425883c10f5e56648e1434f839607240cd837306ea0d3c4f893c914a21554cb58a550b865f242a584d706de0dc41b98375311228c41f591cd0b264d6c1b8837529de277c36d84d7025a0ba4b4f87088b87066c0e586b70b9216f43638375246d15561ba837303920d3c4f893c90396066c2e485bd0aaa5f2436386b7246d15561a785c30aaa28c22e1c34f06ea0dcc0e489f1279229440e584d70b9216f41f585c32f92190448d86c7245119061f5836f06e61424a228a168b870dd41b992168aab0dc41b983753111151620d91de88970dbc1ba89bc869f072c20a8f8e865f0dc41ba89ed29de27320e5c1cb0325093e04f930083970dd41b981c913d64f2451b895b03361e342a28a330396093ccbb8a29065e253c057946b13250cbe1a6997714520dd41b993c9146e1544393858304ea26cc32e88d9123a3de4421424f92e61054c5690690376093c4c983392351093e52187270b06652c4d983530b85072e2e485bd0d8e0dd41b981c913d64f2451b855112e6112c1278345307d07260e481cb0a8a07240e5832f0aaa256c0cd878d12e6654c51b85510e520d3ca0188b7123a6524421434f92e6654c51b85830e520d3c1f58a292a5e65dc4d98a430b871954a364555839607240cd878d09ae28f42ad8545032664ac9c8936c8a8b18e44c945298ab610643fa9364849f10542de85c706de0dcc29441cb833607242b081cb049e064c52693670f1a135c52696a713ba248c1739894849f066c0e481cb241a654c2e485bd0d8e093c35b836f0db21b6c2a2424f832615843c684d72d4e248c48797012d9d072e0e4856103361adc2e485bd0d8e005c1b7800b06ea072c1278deb023a4d52127c55503960dc41ba94ef039215840cd86b7082a1e34394832f0b9216f4363834f09ae005400585c332a625d42c2824f11b2190405189688c83193420a859d13e6657c4bd45c386e20dd4a7781c903361adc20a85c90b7a1b1c2be851309ae25a40db888c8aab072c1b8837529de066c19784d722aa654c52d41cb859e07240cd86b70b9216f4363836f03961b642a2c55523be0dcc91084150b7a171c1f58419233a190492541cb839215840cd86b7082a17242de86c70b8e0dbc1b981cb0a5348b48f984190c9249820e5c37106ea53bc0cd86b7039210542e485bd0d8e0dbc2bd81cb20d206ec0db93510646064a0e5d2270ac21e34394834f32ee072c516824f11b219744db994b04ea0c8c4a980af287a265a127c78d148d072e2b086b70f1a0d3c0e58a2b0a521cbc32e88b7136a2474b53994a83971584394836f06e60dd423698a323ca489445b8419123a1d3a0e4c19b0f1a1ca42e485bd0d8e0d3c26b837106ea07240e59953049e287451086b70b0615342a294ef143e1b64929846d3146493c45b88530b3a24744a388dd0e9e289432686250d1115161278a1d0392072c0cd84d732a628844e986db0a9a1e3417496cf121a2414522424f83921d540e5c19b0f1a0cbc26b897322aa064c19182f104125374b6741c983960cbc0cd897912e61adc460878d0e52093c4b0832d09ea1d4c0e49286849f0cbc0cd897912e62934ca58963046225820e5c8611bd6072c51e8a4f0a9a170a0e5c8611bd6066c26b8545049e28dc2a381cb13ae26640c9424f9bd6066c2e485bd0d8e0bd400b80150b8e0dbc1b983750d6e155c52693550396652c14f824f225a441c17b91b9036a11122a2cdeb0b9216f436382f5033600542e38a1d1442151435b8a4d3296093c4d5910704622632430c19b06e20dd44308a1d144631b4a77893b14ad31b626b8a5b8a26262252bc37106ea53bc4e98a5385d25b8a430c54103361e34394834f09ae15bc0e58a5312b628f44eb858110c1294e2a0856f0336294c2e148fb91f639d44d64a538326293639482113275266619182e72699170e0cd86b703961ca42e485bd0d8e0d3c1b89367149e27742c1816b0b864f944cc8a5532ee28bc5268451240929363c68729069e2364523c91d148b5a9c0c94999a6ce1e3426b906111b6243c17496ce8b871adc3c687290b9216f42e385c3116e24743a9832d133121865228a29148e217446e865d1366652c19188608397066c3c68729069e135c1b8837529de489c0e5895b147a29145148a4711ba19744d9994b06464d3a523c8cf0b25291626b952f09c265dc4d9894f1486603432a935e83970dc41ba94ef244e) (q (ReplayFast.packedGroup 6 0xfac450888b0fae23e442f847313ad11564a186530f3a160c104834d013a65444ec812f07de4e7406a83950fa2274444587bb069e1164369852311b10fbe04e84d72966143c4c4426783260b941f8837506e64f244ed82f5039609c44d1826704ee277a133c4e113aa082404e84d704ce2774ca896e913b227440978395276e223c45483ef0981099e3ce865d2766594446388d3104a222c42f82672c1a507ca9093d51176094c94d933087e302740e489a6869f1e8c287871c84730d340b195ae8397064c17582e5013a072ca97834f015e08e44ea434f83260b9417581cb069e09c44a143ef88da275a1cbc3450426025c905434f813a07240c982e505d6072c13889408397066c0e580a7013a00542e3837106e602b405789a1135a467c14283ee8397066c053809d002a171c1b8837303960e5c49f8941233e0a141a783ef83d611a43bc93fc872f02740cd837506e64f241b884e1069e26b44dc89b722d25ba44d489b3072a5aaa1a7c09d016608e60e489c68397066c0e5809d0dda029c26b837106e624fc4a08527269e02cc18d894b13925c7a0e5c19b03a60dd41b993c909ae072c4db91690a8e4db446388b7272e11b44d941cb8166278c04e81c9850a28020cdc37106e6268c05680b312865d344ea40e98dda0b7a067c6ed0e2d027606781c9039603a42b28397013a11540e580e9019e15943aa8976813b0fbc067819b0d6e1e3411c85870b9216f4363809d06e20dd4393982f069e0fc4764891d08a2236436c86db1376066c2e485bd0d8e033c35b854d248a066c2e485bd0d8e033c35b81cb002e0dbc005837508ad072e1f780cf03361adc3c681cb0472161c2e485bd0d8e07241b8837306ea27bc84593672792293cc179205123a41ac228922087df0dcc1b780e90a821894067854d088611521cbc37306ea4f24ca9896681d3033c0cd86b7072e0fbc074872708aa033c2e485bd0d8e005c1b7800b06ea12ca074c5c90b7a1b1c067819b0d6e0fbc764834f04720fc4228878d0b0e027400b836f00160dc41ba8753123a236436d80e929de274c259d24508af477c91b85710936047498f43f186e248121f7c0cf03361adc3c681cb0472161c0e484d706e60dd44f7908b26ce4f2452787270ea6248c48e890f20d65b3c32e89b905e2652a1cbc0cf03361adc3c681cb0472161c2e485bd0d8e135c1b88373072e0fbc845936713ba0ba4b67890b24424814228906a87df064c1cb833b03365c0406786b70f1a17242de86c7013a135c1b78375248a477c91b849b04122144b7a857112c90e5e1cb837106ea53bc074439786e20dd4a7780cf03361adc0e585c90b7a1b1c0e4837313de29249e48555149d072e1b88375039653bc26b859114b50d96392872311ad072e26b819b019e155c0e588cb121e07241b2839713990d9626b819b019e155c0e588cb121e0d941cbc6db2d9e0b9c0c9436586ea0dcc9e484d70336033c2ab81cb119224141cb879713b61c9c3a9836532960ce44c043658b9216f4363839703361e5c06784d70aae072c4648905305e1c9c463888b1196228446788d30472161c1b2837106ea13cc4d1865d01665484a0f88dd07e20fbc36986d90daa1b5c4ec84dd024e082c3ff851f02ce12cc25b90d30bae009c99d4455813a07241b9837513ce4f24510427588da130c0e89396847308e406785c90b7a1b1c0e4819b09ae0dbc1b9837504ea0e5c8ef9237247e124c24d9245298a1e3422a89e9145e4f240e58a2d0aee23240db8905088e1894c17445586e20dcc1ba98890a250e5e06786b7033509d606785c90b7a1b1c04e81c903360dcc1ba89e714464f2435b85570ae6491211cc0cf013a066c1b8837306ea03a4c448545143632742b8854a81d3033c0cd86b7019e17242de86c7013a005c1b7800b06ea477c91b849b09265314922811d0a5215c493740cf8392066c1b9837512b627ac9e4878d146e160c3938641019e28a4a9799771366290c32a92b30bf603a2067c0cf01d31d5c50740cf84720dcc1b880cf23f20f1c7ba40cf8472066c3c6837506e607244f593c9146e1c9c07486410b06256c04e8a1d127217242de86c706ca0dc41f783970d6a1ab422b91fd0a3a48042b8897309fe194c32c865d08aa290c46a872f136609d4431994b129e0e0c746833b0042033a27fc64106ea0dcc0e489eb279228dc393858303361e344ad88dd11b2224c42a941f1366488cca544578c820dd41b981c913d64f2451b858312b6066c26b837108a20f141ca88d9146a242ca77870d05d2275a1cbc4d706e2481422883c52c7908e60cd878d06ea0dcc0e489eb279228dc39386410b06256c2e485bd0d8e0dbc1b8845707de470422888db10821d5c507839723be0dbc1ba91d5039227ac49c819b0d721ad4c1f82393152446a22bc36f06e64732074c37306de13fc8e684ff09ae066c1ba8373039227ac9e48a37147a151c0e588c7116e4f94393852501d2160c3c6895b0c82236432c8657127202741b287b30d6a1ab446a880310c6226c1bd845708ed1ece2e485bd0d8e0d3a27fca3d09ae066c1ba8373039227ac9e48a370a8e072c2c1878d118e1c9c4ad864111b219744d986590cae17242de86c706e2114422a87b3240a066c3c6809d12720d9435a86ad11aa218c1bd83831d1a008427f8271129d1ece1b783712381) (ReplayFast.packedGroup 6 0x25ae08882eb09ca04bcb2f835a92d3023c06e49678ab664fa4b2c207008e4e7cbd04607806254ea302c6070b5618122f7c5ef2fed258e95a959e897f12fc06b400b801661d24b0c00b310905de005817692b7002cc534959801651ca4a9c00b303d25460059828929f002ca10494b80165e1a4a4c00b2f65251e0059736928b002ca7d4943801637924a0c00b2a2524fe00592ee927b002c809493b80164d7249cc00b268d24de005930c9263002c946464b8016192a00cc00b0031172e00585ca8d2317eca93438d871a10aa094c6910251247610497c28b8f171c223437d804a0df248dc6eb0a1a577a0f8c1ef03e1243628983e48eb30d0c3ac48fb8f1e51da46ec20d06c5135e3c984d688e70cec23948c18416631244dc41b30e1223610892f290eb1434c0a48618f3e5dca428c5f131b1213e35198c290631764745428782660a1a416c50b2de1205e21892f6901711049d444098cce1022401c00b26dd200632e96f885c70b8ca3347fd840a371a3e2c4ef2cc51d6604287588253087c09447b383fe4f62273c4e726f50d061a095a08eaf1e34afc47558d363af2397c4a92f711c360ff92f48d6b0ba4bc046718a0a5d0a32cc0c32ec519063cc96b08b930bbca4145c7889a15bc20945bd85aa21622c4c0bb1021155604086352665152e10a85710a8b1e8c2d3440f89fe103a089c161022514a696e85128a4f1e4cc164523815e057a28fc20d2f31146e2b8927289ff15ac20944f383e609ba270c20d2fc9135e19197ee897f627c49844b78a026082259c65304225eea239c5531411115e3c786330ea11156334826e87db07fc733855f109e522c467814d0b2909fe1ca888b114a116c3b393aa82cb1a3c1e385ed0bb200841b3803504360a9c16888bb101e203494f88750f8a21ac41a88d72c7201241bf8c4d04fe195c1f680af029e05140b2949087e30c5418883ef8c3e12f21e1c4eb28110dd638887130f110dce256849b22d50dc60f381ed0722499c0df436f8dd217ca197d1e1254212fc3fe42ff8f2657ec1ae42f987863d7a133c55f1269027678b8f370d2a3e1a00bcfef234a062c82840158f3a4ef2008c0111e920f348c54011878e0f147aa400b8eae027400b8011002a002c1f7898a849f4fa40de416b84124ec46f9409d82d619cc04e85bd0b8e190c3199164839717641c0419b88da41d20c9c46d210505ae3ab809d09ae005c00885bd002a171c1b7800b06e20dccb4a8a171316283c0cd894903264ebc50a816b0c92093c505419b8eae072a0b5c09d09ae3274aee896a81af1b944cf409d81ae05ac0cd809d2dd2072e1b7837104ee37f450b419b81ae02740c982e502d61384b7487a30b12072c00b8011002a002c339819b13ca274413886711352612439088271315066e06b82710ce6035c04e819305ca05ac27099510f46162426b867104ce1d8c390984913b227540cd812f2b064eaa133c0d7032613840e5826701ae05ac27081cb013a064c10482e532a20bfc2c38209069a260c4bf851b132a04bc9db8895105a217c3ff82f92c190bfe270867311f61e7417f80b3104e0cbc9db8895111620b442f88f32c1a4f54129867e85ff138433988fb134a0c7c14ec6332f75099e4f489ad104e263a0b5c4d703960a74133820b03260b944e6816b13010a763ab84d713120dc41ba94ef0a21099e4ee82e5032505ae18f978e81af1d5c0e5809d002a171c1b8837306ea0a74ca582e501ae0514a5994ef04e603a450081eb03e609ec126826f0ef214fca2d994b0412135c4c4816b12b21e7449e831f12a6531c976416bb29608241a6952f002e004400a800b008e283450b816b0b0e02bc3ce81e110ba609c4c540d7b29608241a6952f06e20dd41f880d712a20bfc197919d29de099a17fd94b2a5e27b44ec8a2b04e6292c3ce8de7304e5bb206bc3f1329654bc06b894513d209cc1ca939d13e1035e1f8994b04120d34a9780d713aa250c133c0af04ce035206bd52f013a09cc0748a0103d6079413d80d706e2252c1ca8f6681af04bcca582092a5e135c22a88a501ae1f5c42d8323250a4f543ae93ab1461035e22a884932960824a9784d701aa035c0578a3105fe05543f4885906464f5217fc06d015e074ca97810105fe517c0868a2885ff06f418d82fe88ab652c104952f09ae1f943e8885502aa035406b8101015e01b451893d727aa312ca2f43f1b29608241a6952f09ae26241b8837513ca27444a48a0d29de161c0578a1102d604bc40043ef86e20dbc6fe416b82d60584509896b32a6144214ec09d07de1bb40e585c9002e280414e82c10e2e1e8413c42f985f24f521f7c193039651bc17289cd2966250c4d1819b117e099e104809d09ae1f443eb88cd2a062774ca889d90b0a04bc3dd816b02c2276cca9896483970dcc1ba93c903260b940e583f113b6099c4a1845513460fbc4ee879f08ae52cc4e895f5251e22fa22bc37506e64f244ed82f5013a135c4eb8ca30a86232c463934f1152209445b97830a1a2764097846d098613043b187670a4a246413288bb1016205c19c933087df02741f7850f2f050fbe0c982e507e20274ca889d904ce0fbc1ba83732792276c1b7837113a2275c2368f691eba0f147c14455aa5e275422a827313bd11564a18937013a1bec26b879d0ca611544ee95012956232c46388cd11a6))) (q (ReplayFast.packedGroup 6 0x4bbe9258701248d42368468f15029a3e2a92ed4f524b93e867d68eeb07a63e827d8c4470ade58827d3cfa11f6212647d352ed9fc21bfc7f24cc999920ba465552eb8366167c10c52c583764b2a8f9cd2905ca333a831d06320df41bc25684af22a141be8a584b122f1418e962904120b312ac8244f139b32157c5b24b6b8aae2daa251c4a70952128c8f94f0b8bde0eea784cf0920c63c4c1e3906e9e133c241e983c51e153c2678483cd20b14b7e37a86f10b954b6e4b081770a794b1ead6809f027a291a960c61d0f114afe27e96cea57b4dfc46052b5802604f250dca1b1a0d4ace26586f8a4df19a449e927f04993c1e78391c382a2470a269c03d09a546f63088642a36349bc95991bd0e0646c2959c7010e0a46ca607c2e5181d4ab67418db507a639e28e4c64b1c353dc6af991c91ec60f147b852a19e9a4a848d352a58f422724951c9530e2d4606042808114c53d2e03e8b34802300447a59180a5430f348c95293acf23f7a946d0232e364002943c117128149be8a0913d0dfe44e2932c32d155149860488948a4a71c042e898f8a4a31844324522d87c213341f35229862e1cdc5095227a58e4c02552caa505ca2aea1f8c05d07e2091a912c05b0135485e266813ca41b0cb467451fb8bbe592a896c339225942360a88149211947e60a48f0e9e0f3c1c0a68f50a3c305440a49900a387052482951c19e725e3489c51b780b65aca81acf23029240d2835d06b230946761208a138446284a8cbc1ed03ce07028c5c7770eda1c5a8b6c33906862cd28b4c1b1034a07ea8aac33906862cea896c34314c125ce02e862123d225cc2095107879a591287bc2e519f9422e10c81faa10f176c32450838bd642ba7a5d19707a63d2a835d1a5082e466a834c4cd07713b5e2e98ed6a0cb00d42f5959c982b30541788c2aa0c3291c04f505dabbe1c6c2ed8952a04b03c400c501781b603640fd4c5398a604340888a5e98a72a440858a668113314c0445013842605c40df4f8f83da07cc07f4b39964a2ce27c1c64b09b93de603580189ed3258429b4ccb9a420b946654f5d8e9a1d2c9254f378efa14f238cc7830eea1c6226ac6eb09a93c5e352829a9d9f0c8c5784ebd8c3a104a745c30f04993a2686690b10e9a43223eed161226a1d348b2447992c214f208ac0e70316008c23c87dd022912264a080190912023c0bb840500d53a060bc8a9b82ea0062269c4d3153539d62d185a103ca54a2664c2e505e2332272dc2230c913926a548e4a9c671404bcb4e11928203726fbce33062526264c494629bd7084c5194de784fe55626f2c49d1f01371e9a18617088d370649e868d900609ba23bc68d08ed36ee1f28df09b2b0a84c254d558ba24a4a6a5d519090923162ec937c8fc70ab476741cb896223143f181ca8927352c249908709564172249c493092a41926a5d79d2125150e2a18ed0998f01940fd4ca399462f343188bc0994718cc31c8d4298db176c9bc98e10d2e1a64307864293471bacb5b40df81be268a2f7c0df0bdd183e06f860e86eb037c1ba4c4b81be5a8a308c0df0c212e9e06f993696ab037cc774a5b81be58fa52bc0df31ad295606f972494a7037cc6e4a5181be6272527c0df2c49293606f97889497037cc1d4a4981be37da523c0df2e55291606f983c9487037cc1a4a3d81be5fe251bc0df30911a9606f86a4946b037ca664a3381be537a49fc0df127d28c606f94e8945f037c96f4a2d81be4baa515c0df257d28a606f92c08f13037c3c441fb81be07ea1afc78d2d490c86101832106be4da2512d2bb1715288e06f89a3077523862e888e10d81150e2ad854294431e8c285986a8307038c0c18114943f17b446a4a1d89ee355250dc4eb1a05285e6a784eb1a95285634782d11d9e4af4c3740df9cb637040a480de94275b4c2e54a11897a16e49964a0f80664a8a506c0130499247e70b891e912f0a6c004822688f34abc44b847894174b64431882f0d1e3b3c2ec92d910d20ba4abc49fd85a2613a4f9c2e1196527c6b13841293df0ee41b749ed815e194ca0e49eb9b32151c6ca49e9800e004c09049e7869a02bc293820d2ac1279646687d703b9278e1728cc693c362fc68c82ef18bd277e2a38d1293bb13ac27b8d688a9304bc9c045438a8615642a4454396aa150c5a849db8b8a636a4ecc0052b510e2e928868887130e2c1c480050b6e0eea4ebc5712a212026372949913a6131434a88092b3d27562ad8934924b02bca3049238f2250c213ac92510a6248c454827493a71b94b3f460f8d0e183a4e8c63d0c7e172a4e6c2c73131272636286c30b95271e27b8503187d26f627e84f71b0925f64be954488ef039c24d8476937705f439c95e1062a63c40e393c8937309943b2943a936f01f4a5e49b5877a37f24d9c55b286d26b63c786312a6926ae31893b4935308042b39962934f1fccc19484d84622134a25498f8ade05cc4c749a5af9613dc2728bee934700f470849a18aa65f724cfc07f260926660be87392a2a121418a49978ab64c824cac07d281d264e4ac81be931f084c9c5498dadf65c524c5c6530c6a5eea4c4c8d310be4bc24c1c0c3003126060eb815892ff157476844f5841e13d2089c729022525ee3c98639067259324bcc34523f525de21993090b72499a4bac05b2e4125cea8a9265279125c63c786311085) (q (ReplayFast.packedGroup 6 0x1a463ca8690af670d0cc67440f8c42103abb9c7332ee5543e016950ea5f3081497c540182665002428c03d10a1121e295842f0b72104400985bb090d5cee15c83030b7616e4b9d824cab27564cc03422b843608aa755c5d91d5508e62c18238ac830ba4ca048f58c1a23d22d9c1712c810db62d9836caf4f1954c72540d86725032bcec4e3302103861a880e0940b0cdc502481984aa2062bcdc1ed03ce06fca6e57959a321adc68756d7ade22efaa8ed6d7176d4c3ea8e80c6a44f105491351e78362110a849d30f2479417ec919164893f127c84944a3a0be128cc8d505fa3ce47b4257905e89ff13fc2235093894a424a207c069081d5e3e8d5918509624142bc6d145208612c48b3549ba936111abc4c161295d5e1e49882dca437486c80d841b23b149ae017926aa3cb125c9ad91e4aeaf1e34bab51d3a68214fa69cd1d31a7127ce4f9978385ca0bac627578185d63112bbec2e5199932fe65f82e51a0d456620c915881f303e40fd5773851a0c4abb1c74922cd5d6e1458310ae9b51f40cc4cf599ea0c8c693574389de34b2b9bca451ed1502632584d8a72724eca0453558ab64e4a8f1d35526a2478c249572b8c96131c01f53938f224e4c9b245998f221fd42cc57259ef647641e99240ade75a4cb798bbeae472fec1788bbaae433dec0a490788b1b16343c456abad8e5aaab8dd93d177d5bb6b768b7a96f342445bc56c7866a5b1ab55d6ab170d5c2eb488bbaae032f2cbcb8baeadf31d247c056f7811a024c00c56b19762599c57b53a982e64ea26f5c34b1bd60d1a5f7cbef2d615ab6b5684f709f62f2ab7ac393283d5bc619d8b04addb0cec57656b7af2e2fea5f7d6b709de2fbab75d519176d5b8e104879906c604bcc0886d90a422f9ab6cc3932cb55b5e19d8afcadab045c08c8018992b04bc64a53a983de07c40b893a881bb084c04b80dcad9b546c04b93e8ad970cec57a47e584fe1f92b5bc5012d615ad6326838aad671e641ae56b1979613ac5e356ab96f6599c57656a78c22421ab52c111176918ee2eb97cd0c7552ce4ac94b291472edc5da8af3177207fc086846d11455a8e5d7979117955a7e32f8661139259cab3fc5bf0b8a1be451656638346405ab2fcbaf15ea57745e24bc9975e2bd485f8bc8ac9f2ec45eb94d317a5593634493131c253a562188e9492d708244b556458eda1de4344563f8ba64192b1ec5d120c958ce7a491310292413ab17c3ab075a4b6a79bc1ef1e6d045624b8114ac4f0c34a235625993a144ab02c1eb00d624c2afdc33f06722c4252dc95914b557e618f8337165556a604680932b5157ce1428310abaf616c1df55c5890a0cbaad7c7392d4156a61ab8931003207ec07c82dcab4344e47f0825121c156762ed952eab23157c5a355899296467a9cac7912729560e04b9367a7d24d9aabccc6d25450a6e14d8e34a6ff4fa4985931b26fd55c6515811caac3343cbc88d6c9297252c67947fb8ff65304aacc00d077d54be52186c6aa5748b428955298756144aa93c51307cd20fe2e9883f06f51bce37985f2aa47172c98fc6f3263d53cea799160aa2715dcbfd550ba646094cb4154fb8eea1e1c34454e98bd6201cadf54c7a98e4292a73c76f2bad537e2df83bea9bb0d241a582850631533619c93cea98f008483254bd94565afaa5dd16d02e23502a5cc2a10d9552ce74083489f8f3f1c1298fd8a95316dc2e086c6a937104c298844c9f2f3d8c7cb84991f09524602f84370a621032a45c0db202e037c4285483aa321452874c61f04912c9e1a18339065a2c9a7e4d0e904ae094c7e44f239e46095477850e99fde09548745477a1be3f7c12a9164a1e7187c3c4506981be41a40fd50e5a1e6095c12890e4a1e744fc12a90da9deb3bd487982551ee151ce15c93aaa8df44fc7ec84272261519e77a8f7104ae0042587c343161d5186c59832d19bd4f2e01f89589a830ce41968cdc99d7184c3244c239a7e308c6a08cfd279633aa661d59105ca0bc46614cc9999255c2a2fcc1b2c1a346aa2dd45b054e0acc81e545ba0fe0a9489554458c2a2042a1dc3492e460d2aa18c14909623d862578f609f2305247c884ad1ec950862818c90a83b133c3c454098c46172aa01c065049938be717847f1cd54ff618c873325e5424e251909292eb00a44ba53e5829241f29ecc6f712894f5e1aa8789268728b49a153af8eee4eba9e3d1450e02477a9dec9530e294e6644489d29a6b410c8ae8fdf22ae04548b04477a08645748b3914525b24e6423b4cb1996234d29d9c5db23794df630f937ca75f188c96f53ab8e72539a9d4c6110e754b1e0d792c6a73f0ae418c939d82f205d44a453918be6172a9c5ca4701454ad600692b4a6ff037c1df537d861209229bdca45267d4dbe2008810a04f408c3809026a6d3037c1de5367842606fa9afd66109013fee96f87889deb3fec77a83d32f294d7691681faa4b34d741f051eb9f1647ac1e99258a6bb0f9c28697509ff73fec80283cd1de54d6e2568492a6a3124c2589354a69b03fc00c49f393e631a2550cab505ca2a829a3c61326871ccc2e5458d8b1a1bcc2e5533b95160b945445331ab8a146298fc3ab0be54c36105992489eb083c27a87631c4d4c262a68d30a5ef00ac7ac4d3999660ba469c52f58ba21c044be4295852a0c64979c7370b954bc61ac85ef2621) (ReplayFast.packedGroup 6 0x48b4a6e813ca51f34e42ad915b954e34e41078c35251e165261ac20f28a251ec60c82f118692e965d283e722b6549c2894ee9a8c23ba2a93c02b04ee027c02f964501424bdca6d83e129f601b44e79519245a0e945cf8cc9154e34e4523820f036241ac67091bba8f61f5c3c89774a2b70f9c5d2915b0a253386196833919c1413e8dd918d1eae40e485b4f49a09e05247a4515b87c20e4cb2294fb07ce00ac139806d139e09dca8c922d075a131c1d28c43154e34e4c8e917312b2083c0488c4b003206c407f84431c4247141f4964d09261e2c2cd88c7119a222c3eb8e0f28a230c28acd1a71e9a4614b6190b0974b2e94a934fdba2b63f6c2119158b29b037c00c463ba132651c129860d0c76451284cd0e321ba3c1484c465b9da2165c5798a75130a2e844c3865ab28f45ec8a790ab1e0b3c14c814ba584e62e928add14f22ee105c8ad4ba5878209dc33983e729f659141f0922d075a131c1d29173328e4bdcca194db329651845d2594ba27a3ce489890a332930084c81594784ee00aca7d917312b212ec20a930f0122006451780ff238a11da8b9c21922e5650634483e101be63f247acf39226244fc7ec88f521b55d16837903eae874f5c3bb94daa287242c3834a1b8c721ca49aa4a17a2ca44d412b8fde939f137cca091431d0e1c6caef89cf0dd62fbc50d9947058e285c19c97449437286c2809742b28f5e042809782b28b3fac7fa8fb7123e3bc2ca1d7d120be00acc325941a2865f5426f99412bbe1bac50b5941a2863a1a8b9ca4730f1450e26f83e6a26744cc015946ea26744ccc32946e9fb7452c20e91428853453c8a584291fb512362469172943b29142404a17943a285ac9fd7fd09a964f627e842aa0bf417c8a2593b83ca256a2dec5bd143164de5e384e5178964ce79e992f8296410ac95d92b010a0204533592b96a201f456659258c3e1ceabf9cfe7229e45ec85591831e894fe63d293f8ab43110405042c985921b2a8e1c3ad007d408e352873a8487090c1374fbf8cde4ae406297f2894f129c82084a922a13e7696f82de9e4f56847ce8f269c3754641db8e1b0be20b7a77dcefb204640047df90398ba65b0a7cecf9d238605241289038a307570c76f880f0102460ab61ce17121145263379924a14f1bac1de44d385b6134c16c4fe19e8245bc8a483d32d86429c8b78fe1320a452287cc25521f16496062826eb24754640f993110dea0b7ac8ec029290a045c0488018b15b0904c56591b89b2363ac80c7890bde1be2c34c00530d1439696f82da9e0b00840138f04894f1294253904c9a97352caaf4fc7a1ca3f1c7f35485ad7e204c07780ed202e5212c7fc6331a2d63e60f6826eb1df03e414f58e980ba028ac72c2571f39638eb17934ab1bb0ae416d40a5a9ee02946ed58db8c661e3c4d0568190b64bb647c98c494534bb47f4470d81b228a233cc63304161e5c2af870d06865a049ca88cd0e021d9433c58d98bd61cfac6bc9d130d9634e6dc9378b1a309acb9358cf92861622b0dc7652c35631e198934eb1870cfcc618ddcb18b18cc33e58c38eca115a7a8c6552f253c9e77d8f5104a23c9aa79d4f3228943d64a1846095370c4c18a823f153531661918c588947014487a449f893e128ac5cc36f13915f9622684470a5e3af26dcc5c52fc92cb6c5c8db916596266c4c83bc86530ca467258bd865a4e52c5cc33b16595cb634493132e5961262a1833716ad486e90d900fa01e6122c59c93d04dd62b64018454b15315c4289564f9a2213c468c4ee3996634c469684bf19c9210e3198842974b2e94771964eb14f2ed449a8be8961719543298b0ab13f63f4344589da2aa2ed419d8afab1334ca42f757518cde5d42c4ad5cf2575403e212900e84bf021412f58878d0e18fca975885874e0ffc2e558758c7a1cec30757c383d65f0ac38c1b3034e07eaa87c7a32a1e169a14ac1750529068e0d781a303f54ebe3bf93ae81f303d407c564793a2479633085f2a3c75b8c5f24493a3c6124c25791e4a98b1e8cc63537789de4dda6cecd9d2c8d47be30c840a9c6338c42e298e8a12f531483a45c78ad6576205ac0b50b8d381684b8e0523dd4b06639810b168d186630c92c0b0df11f4c88586b99223b44631584f8a56120a044c60d011161267ff841f239960ee8ed983b2439497e1ab86ed0c21381684b8e05095a497ac1fc76528855b2eb658bae9ff70d5c7fd4f7992b23de2c1ed1a52036062483c583b88364072861d0bb1f7a106c8615835a67e0cbac16d72d31e61e22505c4b11415371e2df85b90b8a371ac14c2b905b1609e27d85011ad936762728d9cb04b4f6c1a4581f97e213945f558158eee1db438a581197b62ec44c48bd6afef1dfcbfb44ff89fe1132bfcc56b26513aae2558eaaafef1de43544b2d965a0c8c59d57eb83d206f2bf2c5bb0c855f8eaaf82ccafbb250c23357cd8eee1de42f957cb8a6614b422251efa3ee12bc8f757c9a5be253abe3c0e504555f0e0f281bc942b0acc50a4a0b855a282a4f3c58713cd15262758548932b0cdc4ca41138652044a4bdc55112f509d62a68274adff1974b7f4239840608e2b20c78d2c8123d621388f4af4f0824bd3579d84125e729d6c633275949ae15f926aad8f0cfcb6357b984ee5b820e5c0270395060e011818292e315444b845c38f32170a4b4c0b512d1)))) (q (q (ReplayFast.packedGroup 6 0x9cc29885df0c520a8427483e107ce1a1c34283c1139e09dc78285132a320eb41d283ab12b227443458eab2c165faca974eab973e30bc75582511e4a43ec878903921393aae8ad901d20423aac7ff4c2fa34e46142e99158965f65147f88fea880b09cc274853107c20f9c34389cf080a396c66486170c260d5c50182870c1e3f9c5d28b2f30212e961d4840912912cbe664885105b2046c6179034880b088413985310bbe18a427483e107ce1a1c342863d1e0a2cbc5cf835714064b7c16f8ffb2f920b6c0f99605080a408a597cb2f06aa2c9c7374b2f8bbe0f9c28983e107562e9459789d09e0b177caa98f048c530f9c28982770a6218a427483e107ce1a1c3429519245a0eb41d584c70996177c01582b9058a4f5ca1a80ff06924984664462989d214c41f386870d0a18a42895055813e0034aeb4ed7a07236d241fced7107e009c38090569eab3d540a490549e4729d41788a828c5309dc2ef83e107ce0f043399519245a0eac2658cc9173e4f5c3149173164e38547418e79329236d2274c53107c20f9c27485df2152089c0038f23082a4744ba795d0a15314c42748f23082a474430a8e5a9e4713a4791508b8d0e4df42f787fa9fcf396cabe95851dd2184450192b2974b204c5d24f058c7a1a1c34282770492092c9b98a031896019495a9625211536be2898c4b87564d1c2c64ba58c7a0f841d283ab0b1a544c39889d0965f1a9452182cc89d314c41f0868504ee13a45978415014200ac04f9585001a0164c2d83bf245a395c0d14b2f84ee13a4bb8853107c21a1c34283c10ce609cca6185df2a9e00ac1628b2f0692312c5d28ceb013e183cc2d8851148d312e70a8e831e0a398a5d2c09104ee00aca1a954f058a0ae41f080df2c9a252462580ff074e29144e84b2f805650d415c8355068a0c648b998790eee48b416d92b489d314c4343868509d2105413b802b013e616c006954f07c20f9cac28e5b077e132c72b861089d314c43438685078219cc27482733296530c2ef86291dd25614ba14629aa9e0f841f38091088218a408b8513075a2522314c62903de07a40e046298bbe0f841f386292a5e0b32314c6a52a522742274c3e1078209dc33980a12b4218f431f84393296165caa7802b0a862c9c59984e9165d165e8a591751e86652485444e987c20e4c274951d2c5e53c2274c4e92cb606344578daf15e5150e110922530f2004ca2a83551426280c8b983ab027914c65d28597126614c42cb8543139e0f9ca7383e104e618a45cf98dd2de518a613b974f0c5114c62cb8ba52fa110a62148531084a109c8bb45319fce108c7f14063882a539c4999301262647bcc16853100c530be8739791185d439e60b823119bd426e1a4857b209f51cc1a545978a862e941f3964529ce0f84873904f21361134139859707520e94c5492648b2f111c1f483e704ee1134975854107c20e4ca73964529f6273ca4d878b21da165ca1d526586924e7c1a550edac4a48b41d6930f30e1439ea738543174a413c84d844704e663c284dc9e131ba3322827cba51e470f043398e5da2c6451485299051fbd18a62a086289c2f2bcc03f8a749223413cca28f2304aa0074876909b21ce385c48848f58672499231dc5f327ad18a67078dd68a872e944e7827707ce539c1f082730a8618a431d974f11ea49b449985411c1e2e7c6ebcaa70102456a47ad7d11f8e604231dc62907c20f9c1e089cf04ee105422684470a2615041f49519245a0eb41d284c7261e18ec5cf88f522b6095c80f48f5a09e18dc8ac463b8a825914a6d94fb139e09dc3398fc711ea2de4110895903f607f40d6863b208a1aac6eb8e5d1da24b145d9865d16d939765cd8bbb1cba2fea962ced117662efc3c694aa9baf29cc53f844b150518a61f083e72e9e18a259cc2cd01f2252231dc63b11e918a61f383c1139e19cc314878b1672375c724857d126539266648e0faa32144a6ebd7d11f8e23d4b58970a967309dc10c83e10726539ca7d83e70782273c22684470a820fa46eb859701be4c3c9624597ae6605740f582df173e2a9c69c8597118e232444587f31c1e60cc59c4dd78ce63f1c47a970b1da22bcc5d98e4916d918a613b821929ce53ec4e786890cbe18a4a4d95b712664c046eb982d00c76504031935cab6f2784664822305b60a2449d552babc20c5c8f781eb26020b7c664549b8d12197c223899d00ce526a4cec3e129f609dcca080df245a4c3c0fd465b888e56dca4d83168c531a24b9983c10ce65f447e388f504ee19ccb8596ab2d8e5ac4b8d8223089a1e3449d85412ee6196a2a1c27307c2539c5d298f12602111c2a18629133a49b666489e11ce60b6c16f8221057e64ea4ced8f1088e4c041e0867332963ba493686c9133a277e01783fa933b19ccca59763328d18a6139964529f61a242f7865f31a25c3c003800d00260194c4f8a13062a5464314454387c20f9cba78ba504e663c4223930107c2539c1e089cf0a8633244f095191ce6280c4ce83be8a8709ccc78867332963ba42be93db13be61242a18bd693bf34544ef91609f633ec422652c5aa5607ea5d2c27700562e94a1a977104e653ecb2283e1258a593406f8a4703f6312c04f845f08855936a9583e6aa4f55241a28a10a8a300aca1a970528754b1613b9771005650d41f080df03764b14c3c91730026) (q (ReplayFast.packedGroup 6 0xc6c68e82c7308a1c5c37386e904e6088411195ed05724a8c82c862513a21854793838b206a410410788892f22430c8078b8f05a233949aa9481207a446c39190bc871709dc07b84050f423474163984504421c5c37486e720b2274479382232546185431282b904e60c6cb4f89cf1112486c861900f0afa0d1450d838b1572278c6594a1baf22286c9b28aa918222334105808128a5278e04082d11fa5222613b89e319c25e441f0839311110e2e104879307164f3c3948081155941ae8158fd7a05e3f0c9298fd6a0470e9c1d885109a3b03dc20282770f4219cc82c82c7308a1c5c37386e913a2088472d8f271a393d2eb4f86889e4f028404f800d258d34b67a58aae81ef101413b969f0f42273c07b871b308a1c5c8c586e70dd241644e887f51a5a088c72d86170c2a3c9c99840c3902243d406183bc9e4f1e8438b86e90dce462cc2282772d3e0f841c98b93243615f42b995cb2e86474cbf195c69727278c44482e5198a2e4c772c33929a522265588cab1a1e344410386e3111259c2696c4050f421c5c37386e913a219cc72d8d1d8c2a47442984ce596da2eec1038047015a4e3c9b24ce184ee278c139879119c25e4419c96b914f23a8c5c94ce1982e2ac467e80ad008e083c9c788c0986b0b945774c2397620b945c949e393c6345260ec5e92105249eb11917f0e9645da3fac0a12b5a4bdca6d8a5300560b3404f81a9186903de8499059080a1b143d089cf01ee1fd4b5386490e22185cb9f83e72d720b2c79347f581ee273c20287a104ee5a7c3619059212610544e8836f0bde1c8449382c10fea3074991909d213232cc0238f1b05a23cba60ed6b91a0e0ce461747f58fea4c8c6174927880a5a7c1b783930782246c1d389cf185e09cc3fa909d183a32cc68e8d2d025a524ca0f47f58c4a1aac10587f50a82155c2af87f122aa2bea2a1c793124d03de8499059080a1b1413b87a1139e3b9407b96a70c920284ad687770dd61c4430b95972e7e0f9ca6d95c704e65ae42b98c231a8241aa07bc4050f425a7c36190590d8a18f44e8905d12a60dbc07b8511099a131c2208ee504ee09cca6182c122e6408c9d4853930e903de84d8405123609dcb4f90590d8627441b787a10bde1c842f386c50c7a254c2208415139e424c37d80f704e6530c160854319ea339492091d90e7e3dea07bc9d1075e0e9c220863d1dca01b431286ab04ee1e44139822129860b042a1987502ee14e4acb801301ee031c0fd81fd0b32166c2ab88cd15421f5c0ee947b015a33845b8509d8672410284dc3c1082a30bc849d059080a1b14b4f87a10df6273c8af83750e22184cb5392a5082a179c849509995720ce453f5093a2c63cf439f91448a8727d42a14ce58aae1534672833906465a444fa8ba899cb2eec698832d2bc233923fac7910fea1652837c30d324941662029057ad3e61b2820cbbb05ca2e6a81ad59514e932e687b8cb8a0474f5c18883b52739400602388f49b5f36bc7f8994704a642627f8d13d22623ce41e9994a9e431e84874861f27ae0c3c125937306de0034009921703f536be6d795429e1746148cd841923513beea8c8510986b4ad45234963b17e40d2403c9632c711d7ebb5977f14c11b26837904120b24132274d55721e6374a202c9cf080a13a4364902328251b2661a85df0d0e13a420289cf04ee1d7c364880706ae546428b973f2b0e3bec04090012432494430a92de9df72abc45dc2f11595201e5538cc319920204b3a46c9880a13a461a85df139e18f477d951925be145c16d973f299e1b24785475f880a13a461a82730d0a273c13b867300da00ac790809f30b61d7c66182cf2a32386c28b91ff2476475c86385e91176174c403475f8ebe37f2790c02b186a553c20284e90bbe273c31e8efb2a324b7cbe4851705b65cfc1608f209df7330c28c973e986b101428c8c34964b01f458ecb25163a0ba45a04c35986a3fc42748405139e330ca8c85171df6424cac34efb880a13a47f88cc32a32145ca098273139e3bea81ad7611a153bee20a8efb088e63c487c923ca0472e7ca8c85172e7d3fc620285191fe230d64e7973e8ebf0e4c70d8aa71a7230d43e887d711162334a8195012d1a1d7ca4e845b1a413fc62748405139e330ca8c85170056539c16d894f238a017c79097652b0d3c86048811b1e1757146a982f11a01375e53a979714fd36be6d7913104a643726d7cdaf04a6375c79c4f058362291a6ebc3d3227936be87183d31e4118a6b228dfd26263c2a298d7311cb913a620289cf2eb110164e7853107ce0f8427484050c52177c20a86870d0a09dcabe86490c26185490d854104e6383c5cf8aa71bae02041d28de1320132c659793ff230918a620a868504ee01b40158273013e0034c2d84152b0a0efca8c928e880b101427483e71c1e310a202c53109d2177c20282b90c52088413982c5058e0c6c1f083e70d0e1a144e78daf068a511c6588eab85b60b6496f81f30c2a5812658c62504ee33245538d390c7a083c75581ef03d206fc2a0856f19613aae13b83e70a2634e4553820f07c20f9c1d584c70b1a1c844b093950a82124cbc885471a4936be2ef82b904420b146d78e5b1992574c84d8ceb0c2a0b64bcd96049b5f0d241aa86870d0a18f46d74cb1a69e4e543938cb09c9307ccb02440589d20f9c72484050442) (ReplayFast.packedGroup 6 0x98441188210fee1f6442d81970a82124c2938aac832f08040cc819703a60524066462980c618f40398c9d082a0f9c28483c10d0a177c139805b0f4a09dc31483571ff64b7cc4382db05be39cc242811b2c4e07ac0f281f30b4e110421a806b16725bccbb6865b00fa57ec617465b965e57ec8aa810d1f4d18a664e841507c20f9c28483c10d0a1e9413b8aa7173e2c7403e83430afa621c314865b1fd63edc7fa90391de1196e2be82770ce661e4a4294550026616c9bd83bf09263d242f3883f1ea918a620a857d088215ac30cca1d165d14c68fc8fa680c701cc3d280630a6218a428586188c531e94c8f86888c330f04b22931329f628f46fe453180c6016c03987a50d12539cb4f9673069e2224c18869d14010cbe27980e880c70cbc03144ff954e02045cf440fa51a103c77f83cf1de5103e1e883d520090cbe03985310c320f0402d87a50d12539ca7d86292b6e0034b96930080c7103c039853100b61e9413b96450d124c4ca7394fb2b6e489c49993012e5a5eac003800d00263984295811d24ca54ac0318cc312c633841958b9305b60b04197994480c724cca7d87a507ce167c031440f84e601cc298805b0f4a105464e84472c8a1a2498994e7089a103c32f84ff001a019c40992650cb61984661941312c6338419582db12220b0464146618f4a4c4c1f3859f133918661e087a5088e4c4ca7394fb0c52186400684fe8a6314c41e080730f4a09dca7d8629000a0034c3c8c9d013d14c602d80730f4a09dc344931329ce198429884150b2e0284b8e8ce12d3e586438b4ce18a2a5464661459780e609dc1f3850907c227641df453180e61e94344866129ce4c4c02d85310b2e56dc67e969f05d631ba2cbc0730f4a1a2498994e70cc214c4b22806d00b609dc64e987900be110c2b58bc928a245b4617453180b601cc13b83e70a1e14241f083bf000a00344a78cc9193a61e202dd7310a62105402d859723a21854659c5df0c91165e02d8531082a01cc3d2827701423284b8e95851016069489a85972a9e4bdc9148ba39a822ebc1918ba28b2f561428483e10bbe00ac324809f08131024aac45318b2e19cc298459780b601cc3d282770ce65cc42cb80a119425614405994b1dd2177c97b86852e85165eb98805b00e61e943398c9d0c7e18f422085a109be165c951850f2cbe45b47f88ca9858e0d2a2cbc0730f4a016c22085a109be169c0f481e303fa19ccb98859704ee327413998790d0a004cc2d8cb3195133468b696ca99531a14aa7844100da1894a4298872cbe45b48318ca91a0132ce34284df0872110464e806d0c4a1e942849485310e4dec8228539155a32a45f68b7323c62f72654d15504c24f341ad4aad9676154c6924a2d94ce154c56c405bae6228b4be8805b00e61e9434496732d3e5862516c05b00e61e9433986892ce65a7cb0c8e5c80b75cc4516805b15592e4e8c0968a955b09dc33999430a61016e0398a2d04ee02840158215013e016c02f8aad20be1e9467e8bc11a8a39846508d3d1a7e150435b872706720bfa556c7a507ce1424a7d9940945b28b420a86730a6201cc3d286890cbe5cc4a7d964527f2327420a82770ce601b425e987900be110c2b59485179251446d74a2d80e61e94344865f2626327413b83e707c21424c7e800d28aa13fa4e7c485208915ce10a84058a2a4b221c5ccd105ca34aa039c073071615cc20287a1140203a43769519026e04cc38e8717145a587a2b9c38b00e610143d08273155a1a14aa585df044e001c00494c11e2e38d4636918a88535e44bc1438b880a0e2c37687a114021c5c0398428871701cc55685df044e002400295f12a9e1a141c584050f42273c13b8ca9308a1c5caaa918b25461ba431e86150ae626d4444457387c24dec1c983bf172662342b9921a9953101437d867324fa31146364aad871601cc5568404988b07bc0f4835513c606f4587cb0f16f1304637490a6955b1e84344931329f659cc2f18227000a49643148889988a5e041708ca8871701cc2028889071528b61838a370cc6496428848898dda28043d0871708531a74c18438b80e610143d0842907161a14aa585df044e09cc1a58347000e00240b894c11e2e11c4abc438b84ee0e2c20a9942871710a40398273139e19cc13b84050f421bec1c58889155a3f8451694e70e2d2ab6c02802b308a3c9a444c405139e19cc5568fe1111228b61a5834702e21e842f187112c8628b4003824b266e1b3a556d32d300a16dc2dd967331ad26ee3d087112d4d2226b39986c8853222420a80730852177caa7990a8853222420a8073080a1e8413b913304e62ab47ee842931e23f1c5bc89bb0ae52ab620a80a12b5a00acb0c809f308a5554006805f027a3c147ed48898ce601cc444954f0a6122263398073080a2224b3996190a612226c36840487170e2c7414073880a1e840398a010dda03de160871680e703dc44484052aaa1bec74180730596286e6de81491c01278e70a8db5255a39e471f80350c0a17ac168946480e70d9c70a821b04ee19cc6d98e63071600d401085eb0ba60f4c814906511be0b041658e3d1bf203943d4804b00e63754015809e9113101437d80f71d061054aaa86c329f6274475f8dbd0bce1cfa2bece831c2a39e49568ed6871738546d998d91cc503de202827705421e8437d89cf01ee))) (q (ReplayFast.packedGroup 6 0x138457140bf817e260a658d24923be0f4c7c04ca9841e6592652c6db1cd9320e1d886f298b357dc3544aad835a06840fd452da69614b4a0e8aac988b01ac32542ff86460bfa617d1db246612649244bc998c626246484b9389fa2cca5b3cb631676299c2708b5c965f131c50e4ac5b012286255fc64b02fe006426e803b03f52abe287850b07712ab65229340941b5c34b2d4329941a0cd41944aab8a8e3532529cd0f064633c251ec3351a4d283662c8c688d475784353831306221a8cb0e49ef82e614e24f1c54d16cd26eebb98311127a63e24dbc28b1b81267603f80d092771ddc3bf87830b190ace15988f59ee6484c8e583cd23ed228e5b0807d15b501960328e8a90a3187c1868a0d14a520fe4b0853e90470244ca6480babf25ea459b47fb82fa624c14595ae8feb451424c915c8b2f165cb854661868657ea32dd4f504ae46c2314c7030e0a40b2308c18f15e5165e19c8343167915f610789b68a630b141a5447b9cbe11ec2e544718ab23b42202c061198d069e934819780124c9a039c2551f89018e9d598f12791016e03987a5032e13fc20281f900c6189402d82772b0a55f42be831b0d0a11c410a8e61194206e424085411016069c2cb95550e2e4da43768dfd11125ae472d8223068a185406185310c2202045628aaf15824f8c5554611957e33f469f8207288114c6130882110b614c455085271a01165eabe82c726f111c6031840500e615f43d283490696396c15c861708e24eac4ce457d80c6177c03987a5032e13fc13b805b00c607e4202957d0d0a15f473084812e3a561432486130c2e185492f94db01860edc6fe88892d7235042cb95550fea32c465c45978df619cc16089e3137515f62ef80a12afa5614324861524be030c1db8dfd2d7245b47f78b93200513fe3759612880b01cc0cb80630f4a327431f863d254632a40cb80630c7e01cc3d2863d254610141ab8a0101d21a740f289d112764de42d3836f0bde280cbfc440580e6018c0cb863f0c7a1e94951905d0a1632740fc86fb00b619ccb058685080a13fc3678c6d0d3a311227fc063032e01cc0fc8c9d0c7e18f413b905d0a16016c4a987a525461a14202960b04e61aac31292a5058213fc2be85a7088a07f40f181e931e2183c18887210b2e2c9c1959035008e18449ac8af28b2f4c8cb5c8d2d0f261d44a1f982a8afb07e464e82730a16137c13b863f0c7a254c20a85410ad6167c2be85972d7240d4023861117721c9c4514611867630d22cbc68522da2c9c12883552d063c84307457d8c4a09dc991857d2d72183c69687210412510a27fcc9d04e61e9413b85970b4e11140f181e931e2183c18893292f9613fc308832b165a3e840868619986a2bca2cbc56b064a13fc3088bc90b2e40d2308d16d225a165e0238ef689ff3e7cca2440584ee553cc3c9455254a616c4f741f98a1e0f9a0cbc06300b601cc3d282770bbe07e40cb8649080a184c30b85972e3a328428a880b2a3213fa2cbc0a124ca0d2c27f8573826e60a227fccc9198613fcb3a4405832e07e403186850bbe01cc02d87a504ee5614abe86490c2a101406183b71bfa258c6618a030ae6196a202c0630bbe065c32486172b0a07e4342807300b61e9413b9519173e330c2cb8dfd26465c74ba19001099636f4308419783f2018c34285df00e6189402d87a504ee327431e840518862a9c5cf8cc3163a165c1638dfd00fa0d0caf7834904c2208c3fb87d90c32065c2a085150b4118665cf8b1d06862a9c03e826110461f643fb83550b1a1ce40cb85410b42131c3304405aa324b7c16f81e50809165e5cf8cc3163a0d0c99141f980c61a142ef80730c4a016c13b83e70a120f84314883f042a3284ac286490c2a07e41ab85970636069c06f83bf1022029c0f982d905725bcc4f0976d0102098441187d9040e034a2cbc27700c61a1403983e70a120f84314883f2b0a165c2ef86490c2607e41ab860f0c2a388cabe848104e61fec650957b042a016c3d29743155a204442892750c3228f465888f528223c3c0a4909691eb020447a4a3d84ee01cc3d2805b00c61a141f3850907c218a441f95850bbe19240fc83570b2e185410a8aad10220efc002822707823f9c6174619947a1862556c1ed03e606f4a6782d8947b0efc428803b24ea28f4298967917d928f62989679065a33e22cbc02b20a907e603185df0c5201cc32486150c2655f41f3957b2b0a0f8428483c10d0a016c3d282771992640427f81f91c2a08d440885971bde37d49298dd0907f18a403183e100e60f9c28485df04e620fc6758a3d06ae422c1a59265057200f416c4a3d8bbe1e94324967f069120fe03987a500b6018c1f3850907c218a441f86850bbe09cc13b95850c921fec309865b2bc20c5c4cec57b2ed1196e2ef83572a5e028432d8a3d133a2784040976c933b0884143811d133928f67918a3d00fe385c1788b04947b2ec457b8bd32e222f6a4cecb272f1e64aa32dc5df06ae54bc4ce95f12de6089c32d800926f526761ab8221050e4dec08e8b2f0a622cb241fc2770142332458e84ff107d24461748ca48c33376430c483f973e310cac2957d1cb60d0c37c8dd90c2118a603183e100e60f9c28486850bbe09cc312805b0f4a09dc64e863d0c520c6c1a583492bde0ae4163835521164eac50e90e50cc32a9c5cf8b1d00fa) (q (ReplayFast.packedGroup 6 0x47a412687350a6d43762fd9808a18f5dcc2e540efa9e203ba39ec6750e79430e45495172cb542f61048207157117c62f883bea1531d8cbab501f8f22166a7e4cfc9203d1f7e43887dea14f49143a49242a13b02840d8906086f7174c1bd509b83fa06fcb9944bf976e2e3c5dc84bf1741403e3b1900ea1330ce4a2141cba0f244948ec81cb248927b600c89ed0135424655a979715b5418e0cb96bea0a71ca4c5e4a518dea294280cc497228d29ae2a68a6aa01f1e343a74fe192b24d327d3cfa718d13e463c48f8f8be625827aacf5508553de68d991ad093a414a794c26f1f1e1a32724ce4901d1332e0e29273022e3de24f6c95901fd26de4db8cca937b1e3c4f64705937a15043824e5b85e25e72717c33f2121320e3358c8289ff1e8c27f4df58f2660aa121c0bd0485186e09a986e84db186c136480985e25b8a098c1311011127e24f99309bcf194c6f34d7d800a5caa69fc2132b5131162dd8e2e981f50c47c84bf58a024af25e4d26f2e4d2dae8ce922896671434ac9400b8bb6002a52cc7832915278e0be95ae937b0ddc9a8470586ee4d6a28eca590aae278a0c7c64f0ca2235207ed1132162494c8d540ef97ea154c58040178a3a03bc00b85a303ce418a00bc647166610c413c92bb06b20e1c21f8c0f0a3a03bc3128219002e04746ff8a2b04d22f2438289bc802f191c599843104f24aec21f8c0f0a3a189407e8d8f2c5254144de9519163a0cdc00b40fd9666612c1668c0f0c8e10c413c80ef07ca177c28e96e1070e10fcbef91fb201e1a34b1780fd031d1c16b14870516d6054477e8f5304a23ca2610c2512a992f267d08e171791303e0778647181e10fc1f34c0f8a3a429a599c0ef07cd26f6a828f891a7e194c4de8b32972719bc29cc5391b5d2cce6bc89891af92cb672d85bb268128be68d8d2932ca349a308d2df1fc11476077864708760f9a279cb9316590cf61a18b1c85130a2496f82df127a13ca077c0ef0a12191c19e86250bbe47ec11096e10c8609e4bef8db920c61a3480c91490c2a07b40f380c1050e10ec21f92db245205b4240851d164e5dbc599951d173e4a4cbce861122c126de17897b091d3303c6104539875237d21d5c55f17d106360f581f3188903be517821901de0634c3c8513099a54fc523418d8c8e03bc21f83e081df28bc19e86470782144c11083ab08760f7421880ef1bfe144c16686a727b65464aaf40efb11253bc25d82210bbe189413c8263031a0afc08e80ef299214e418a88e9213906360c68b1d21390eae2ef86472bce191c19e8a2f086a08842ef851307c20eb41d584c7130737442bb428d851a26da474cb9f163a34e44748b270ab2260a84bcdaf077d23a65cf8b1d154e34e4aad834311d12f266cc8adf1b3632a46be4a2f867a191c84d851321325ffc048864b087e09e45178bc903ce425a517c35912a228ba853d27320c542768a987c12149426e323844121330cf484c827912a2418a84ccce120c7425c13c433db0960cf428485df2dc247ecbef9018867b57c419e505989e60b7a826c007254d40fec688788867b612c19e4bc9838a02640e08959075a0f8244bc5df112d06360c6983c867b137c289909904f25464c058c43067a10ac3648bc8867b310c31285df265a0714826903f21160cf419990590b922efa826d063209a0cc4ba28b66a09b37a45a09717209942662a0851309be5464621975d2f1a61aa84bc5df212747ecb70826ea07f40fc89d818b1fb1422e845833d06662eea845cb0106622cf2844d27122a1420e2b881c49017202c901506395e62c04581888d14b9417e03f8a7aa0b32e3cbcb8b9aa0ab62548a45039829a0544786501987c2403e79b8278a00701f45bf50018102297a136c26d26e1048601495ad02412796c9e89e49feb5b6c8b34ff1a4e649ec9e581c29fcf1c046aa4fe19c920b7a3fac7f522cd3f7607380e522453f6ec05851292771dbc49d4fa7841e2a2a7d0d7772ef21c1638187052491196609b86589f3f4b7c2e58943074e17ca7b9c5dd07cd3d1e9a383169e7f4f1c8ed4f3b9e8e3cec24c8f3e9eab0bc45884f4985e231aa56cc50f324114768d291ab2336468424a851d15b13cde988826e9e435024baa84d8831f48e480c91a31c2e063c52c4f178b823cdcb9b4ee39dc6349a789c81108c619ac1de4e8b9d1612bc24a90749307260c5b34f0fa48a1bfc9204f0592862042248c491095246ba3c2c4f10db204bc3c284c4831b063400b4ed79d1648c424e90789d1741fc91b8497248939768449257093a493272dd5f702e60aaa71fc557113d385e91c923f092a48ba700c051045537d605f84669bb31b6c09692cc9ba305dc41f4dc1902637fca044daf803202fc9b74da3842a06f269fcf891a7e54126bfc1e7259135de1e28f2c9a8b416c83d83d31e1906360c6818f1f4934fe10493b49a6304643258aac9a4b25446704d1d8eca4e8a67cc6e526ad0aa6154905123560ab48894b6b9e2615945b549e5a84210aa2c9c9e50b25296e08c8a5a99d71e5433f452d948a14b2672c7a327790ad6556986885574d04afb85c108f10aa6154903d056a44aa154c2a9055641fa670c1ed03ce06f256ccd7715b234942708d92998f4d246804cb993d2048449880f105b92b8eb9f8ae3079e0f547ad4ae3a3b60f447be49838abe154c6d18d311afe) (ReplayFast.packedGroup 6 0x37940678c349bcb259452e96e915ea2bcc104823715d609dc58186550f461ad457e8afb09ca04bc50c8859115200541e692170e2d25964b28aff8a1e1c6a374c7170d121b9c37489d092cb2bec11b8aeb0d6a2bf457a8047015a081c3d184e5025e03543ea87e91152055438b86d31bca130a40ac0ad0caa259211bc6b515fa2bcc11b8e5b15f516f62a09800846f2bfc582850f1d9e0f041388a5d0d6a2bf41a7871b298a1b4c3748aef046e2bec98b811f09ca411a11bcb0515e6098c09789c915f61824272916f1e82010476b82f50482438411b8815253e1ebc70485bd0c093b5e5798af106920c8c89c4ecf95fe2bcc1788c35160a35fe376834e95ff2bcc57f80f785e20bac61a8b0515da1bb43d180f714012bfe35a8afd15ea13bc1388a5d15e604bca5a87e910b2147c1398b02958b1ad457e89ab89ca2bea3f2c78f0c6253da37bc6eb069d1ad635a8b050326142c37587a32fae07a499c87888d6b1bdc58187a50d6a2bd4284950714ba081c0c9871d15f22bcc3cc82f106c6217444986f716061f941c9941f04e62baa3f2c6b515ea14241f2471d8a120e94c098d7f08cd1bde37b8aef0db62bcc1788a1910b2243c95f8afa8def2bcc1788a1910ba224c10486b515ea142437b96651c5204ec969839315f2376c52e98970e3a2bdc2b586a705b91c7632989aa8d6b1c7435a8a5c8e3b141413b8b030bf62bcc38ac2f115891ad61ca8af289b34a2c5754395840e011c282879905e260740af419389b22bd40c98b05072a2c0c13b866314ba2be4023820725f61f543f488a90d6a5974577951915f90e560c98b0509b22bd42fd864d15e608241788014833702bc97d827f0fa1064e0c9866915d6199c57c80b324ea2c0c7678b0109b22bd4326819a832749d45818ecf1602136457a864d032619b43358aeb15f202cc0cdc4ff323e2bf426f812f20da0e5413f8afb0f1e223c47996ff0cfe22a452e863109822bdc23685c715fd064e3b8877f0e3a066c7678b0109b22bd426f850b15fa2bec097967313924c5c08f819320f2158457b85c71bbe297457c8047040e02bc3f2815483272bec57e8aff1dae0c940c9419ba4ea3b3c58087150a1659cc57d8afd1606272498b811f31a641f43188af70ad62bfc192819a8e2b136457a87710efe1c544e49317023e2bec27d9076a4eb3b3c58084d915ea193413b86630cca297457c8aeb015e011c10392fb0fa2222c836845b15fa0e4c285980703ca5f5a934c30f15f513663b8928d251e2bec26c8a5d2546541a4c6d27515f9075636c872708da53f445388a91172236c0ea939689b31364581928f251a49a457c864d015e49f457e926d07262bcc4c6845aa4fb49f49475087815e081c17897150cbf4ed442e87d9112650a406944d995f609dc946865f251e1dfc27e92a725662bdc05092ad0d6e49d457e85092d0e48fc0f2908709b214acc5852b3a51a4a9c2b592ad95fe4a9c2a0928f09fa1adc3938af304ee297410386650cbe1de41788e6d2eae1b6c18d832321ea2bbc57882851d854a9e947928d0ee21684951caf30a12396c57e529386964142947cb050efe0d3c9465269a4de49a4946cecf160149a657e9269160a49f657d92759cb62bca934c6630cde49a2937c3a524d93b3e76791ad89ee2bea767c5910ef21dfc57991ad2f2e0c6c1758c3515da5c7c767526d8ee21dfc28495e4a4d35ba413c5261b04e34f292fc2db0d3a172a81fd4b1207d281e5038e52a4b309dcc475257977a494613b95ea9f071bac7c14c4785ca0bac62351cd97662ebc5b68b8f26ee2eda20ed1dd239a10748ec524d884665a291dc56d2a113b661568ed8a31b133409e4d479906145a531cb4b14c62d142708b349a0335446808d4709c22b0a8c1c63931fd42de85b9183231948e6024933d2b7948de04b9484a45f204cc8a521ba3a60f828adc2130386045c08c915a96bf3cbc89383d3223515462a8856716bd48662ac96dca42f1b4c262521387e205c4aa45203add2543a8ffc05d17153c3e7879238a3f3025c12751efafbe592c7a35175875a45d28f1ce8b3139093e109824ea3af475c27e90e3a1c60d0c5a051d789fa5b5a8e9c3bb0a120efa8e8d7df0bba592c9fe51cb86be46e63b196ce9daf15342b28afe9abf2d3468590bf1abd3a2e7458ed6827b00f409e51b58c7254328d9c4cd0a2946b6580979115e54676b5b8bbe9aeb62bc3198d74a31f5b445de5181afbe11e28bac64b2e9545ce00f963ca0df144cba985188d4b1a9483787888623588418847ad86d200dc3d645fd8bfa56fa116c5eb045945b69a286029c73094412b8e38a2b72504556448b8916128491b5159a80609ba8aac5ef07793ce601a8f38998f331c6a75151a086451424d915ca27b630496e430f8aae44f20f8c1f1061e13a288acbb517ce42fc57d50b5a276445485a91b924a646d289bd13722821264898513d8aca2c02899d6bb278a250a896d185234e3d3485889ff226941268a583732091443e68497911ac13f3e7768eef24a63c0a7dccfb924a63f3a856d0ad231e443c9299130a2470af49fe50f997d25e445da50f792761372863d2c3218d43d6b6386612dd943cebcb8af281ff0ae407f50ed801a537a873c26f22925ce24f8c03f2965019e07d80668a6b1ddc3b693b280cf019c29a89f0a1c70ce4b784735aa2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67415f82c503ea27d45b5823f062a2f2449f877701be17ca1f8c1a70bbe188c4a8827321250aae15583f10c47559458143f183ea06740d48029034e045c33280192c162e9cb3980df06de462c04f82c5057e0aac1f881b70c4610cc3be46238886188c2f292a504f12e9e0d382bf0052045c332801903ea06740d488ef01be027c16282ab09be06dcb05806d044609e45bc805b193a499c9158927154e34e410791bb136d23be09b82d88efb016c15582788ccb0aac13c809112b90aae0ce81a7057e0b14b0580290cca027c0d481f512a207ec325877d062a045c00c80df036e0a84477967304de088c8f4981905562e9c4938e891eba48c489289fb24012eb65d6908922f12eb65d6916b0932452a5d6d271092a451a5d3d2a1226a2e9c89591af217227ec8cc48ef834e07d40ce81a90052045c332801904e60b14b05895103f6192c06f8931036e01b428a801729a2249c5cf8aa711de556a5d3d113234e494c85848ef840e26f44db477d8eda462c9f785128ccb069c4a8805d0cca1de4137466580ba069c4a8826f00ba00340d481f5033a069c4a881fb057e582c3bf866505b6296c11184c90d52186a0d3d45d0b72069cb8281a903ea162c9b98a2a834f582cc25954f034e016c13c81b7036a06a40ce81f500521df400780df01821a344a396731886249a3bec0292a76582cc25954f28ba069c02d827911de027c8a481b7036a16e400c9025295a249c621918b0ef9247ec2097e7228123be0d481f50052016452b47878e3648f47d088ee8efb3884209844283eb23b4b058ecb0efa1e1c0fa8e8309323834756477d8f0e247c0fa8e83036e2e9cb0583552aaa54fc064877d1b8636d45d68db2923f07d4741960b1c2a39a4773891f1b911e1e0fa8e83174e582ca9f80c91d723b2c2558dbd0efb385401a98cb1d7d1dd60db843d2e3107d65d387751c0e555c2f2953f31be4f84b05877d0f0e1e0c01495651be24e249338623012e37fc0fa86a907ba4e425d3d4fb16f3559402d4927924e450489d8747227d2c1695595be91df35943198bce88c738bc5bc832d06723152210c42125c60144477426d88c209b42314b0380b609e2580d067093a481257ecdf100b52bee79c90a295d744d48d3870123550aee15d8aea891328c42444af98c1a4b94ad54af7a2ca5d8c89a4af583fe5bba579cac5047e0a143bf87792dcd2bc62e5893d0485101695a840485cf1e741a682e70db654b428f4aef836e5212576c43127ed2bae0788e1103562212562c013000e08fc3464a5d8bc207da462c4b1118926ae213972e931b0624029495f887a325a456c8ad03c25734261470d8e1a069a4aecc9700b5248e21d864691d710cc96846018b9e180447592e0923709dc92b48dd91ba3e547b283cf1f19237646e83d107a6496a46ed1f707aa47b240ad8e70a3d20067c087491efd1f1606981dd21791d761048362819b0834066471d9b1e144c8af47199a7a35c456683951a1d1ad65588c171a32205468b461bb16609e230ccbc3175e29dc2708bcc8a5f194c84344d9a0be2f4a0fac78303ea3acc38c991a87d707b40b89158871349bc38e42378a1e0d3cc9a895283b3058c9d341d18cca5b820c9c19307825b14b5697bd09be0f0420a97d703ca601c1c48ae2832713ec0c983c12d8a5ab4bde84df00a663ec53d807f0f461bac88a861b03a2198c2d481e703d220b45d3881083a32faca158bb483270f04b6290112d59056e1f593c080a7014c580820b0f220744581819314ba08dc0ec965111a6217c579815b2fdd08de0298b0115e630d49348934832708dc0c98b04846f074458180531602082c11b8af712ce19541388aea846f2bcc0298b0115f613dca69979721ea0c8c30c958915e1076602991ad1601056e26b831b0a5e43d207bc791124603dc0ad41d183262c140e88afd00a609dc52e8b010f22082c48d8af51182011c46687d704ee076452e41d180a62c0427590f303a22bb41758af283a3014c58084eb0f22082c2cd88d310be07420ecc27309b1074613b8a5d00a62c041058af3100230d20c9caf305e2014c58085032f2d050e46681d7277d03de0eb81d103b2050a029c7c50d5608dc57586b515fa04bc5798465160a064c52e80f7158a014c57a8047296a1fac3eb88be80a72bcc07b86b515fa1f143558465160a064c52e80530f262372029c6b515fa1f143558af308ca2c142878ac500a604bc42c88a9098a0e4c1f2405381ee08dc57586b515fa1f143558465160a064c52e80ad04120d4c097858512be25743ae87670dc21b9446e885910ba21543f481e1104a24641328053135608240978df327e6038c02080452b7652da4b2c12f09de52d2400c793250a135c18d852f94062bc2232c20909e21b641788e6c83271f1413b8b030d6a2bf4b748af509de259457d86ab046e2bac0c9898d186a1bb4739830715f204bc3ce84ef0166379c32a8209100209fc0a483d310aa2274479928509721d34bc243078f4628dc1ab96e908ca4f84c40852f3132280c1838a00931b5ba457a86b515fa09dc581879d046e2bac104836310ba224c8368ece92cb1ad457e812f15da4c5c175816a8f8b1f145828afb0d6a26323e2c96514ba5ba457a827716061e8c35a8afd032637948c58a3715de18643e28ecf95f2382610b97bf24065cc26f2c7a315e6) (q (ReplayFast.packedGroup 6 0x1e0c99c960b2c326014b8292f713ae223c20a81f11a8244b21f7c783036e4ce44a1805b2c320b04361980500ba0fbcb82888f049a603c2df83b725ee397cc9f43ef80ba09c406c84bd048e64545c585bf2c3a13541db41f1ad5a5cf20dbc1e90bc6250c02d964b00ba6344b0c82c1300a1e0c1ba87130e22187c1f784e903e227249b98271312617ccb8292f7165e06dc0f493ef204625cc8f39068836f07a402e98d10f060dd41f7827125ee105438996190582601438884e93126178c30f89c90be62cbc26f894300b6592c0158bc92c161bec355806d0782143c1d38dc312e6110c2a0912d0ef606dc5da98a7139b0b945cb477ba2a227343bd91db23ba446c7ad90bb0b9e0b44243477b893641f4786907b0ef640c24e6d0c523aa48cc4ff8f76836f0ce40db91dd20fa48d424d8a2e836f0ce43a286331576347c0db8d36928707a42f1805d31a258643c181f712860dd41ee861f3171250eb0587ce911f05c44e647cfae7a40e4c99478380ba1b2ca548dfb1ba6092c1109805142605c43e7457f9b2634a485f8b628a3b14742a985650afd19fe256878284ff194c9db827f111e23cc454966d0cfd1bc610394388cd72c9c62d4667b1f61bb43d182171ce602ec1838f13149e4f843bc86670cd64f14c2789c90de2250a6d4c20928e1197e1068653015e197c28f4c5b80a60cecab34c47a0725cf2582c7772685286e13d86ab05992856117969893b7047c82849b59a322ac49678caa90db311cc5a429180120a44bc34865b10a3c12411d12306911f861e089b4882f493490f8417248509b6a6898f104d91f1e21998648f0712ac83f46af85d62eba322c865221609448174029806200a422645fd840e4ec4a5a44d9b256136402944878bd62c121c5c3d3248d0d66ad2838a84671c0483f41e983d237c4119435780a2182ca4441f598b637ca0f7c36b00a258da0f4ce5703d207d450d41e99bc24c2ca9f930b2a82554c71582330bba07a40f783571cae00cc1138359154e2e7c040825100fa33247378b1d087657bc0df4359846617743c195df2aaa0f7443786c32c8d0bde2178486846708cc75f42358ba6502a119c23504663a0c6d982f71b56552c70a82c7057237246d884b1142908d602d82352a7e01b498542f786ae0b14b059555188508d6119805b2a7e3a0c11a8ebf0192385401a802106ae0f4c1aa80490df61efc3e3929710da56fcabb8e15058e0b1417b88231cd10bde46287011bf108ce6de8e8306b2016ca9f80c905ee554c1b38e150436008401a85fd1cc6387c72683d31dbe09441198049046a37543df8e3d03ea56343d445fd9d060d64aa9805b2a7e032470a82f70bfa27fc20a86468bfb39e471b82511bde07d42fe4355806a00842e985eb07a645b217bd5530bbe0d5c17b83551cc62e7caaa960b0bfb052470543559c2a00d4010836704360d5c2e985eb07a6632c9488049082a1efc3e3864513b6239c304860311aa1bec3578b9f2af639a217bce1506aa0d5c6da8db31b5a2e7caaa87e11b620b4417b8b8c86b33afc02d953f01920d646de80c91c2a17ac74185d306ae008401a83d300921f1c47386030df62e7c72b43599d06385471c823506b237147238021006a0f4c2fe43598ba638541aa83591c2636a46da954904a636b271cc5d31c2a38e412b8e131b6938e61aa83591cf6399471c95751d4d399670a8dc513fe3992723ce15294a391a4c9c00f022e264a75cc2a72a71242628683e490cb094c12b8fca8b5f0e0443287af10d223c436085af20511cbe484872f095e125c9274eb3807e2522756c3cd006e48e274ad1b7202e4272744d5cf312647a2718c02b2771287e1b48a1e9c2700d401083d320ca18d49484e078056028a414c01f220d0b5616a88289bcf08bcaf04de584a2014a6bec08d033a24c480b4487890e21bc00380091c6131160068d7c95df1714622454f83ea2bba0ecc54f03b11bc6378975e90a31db44284ba98aae2ea20bac1752eb5370e10590bc848719a41214c4b84ee47ea386c1f50e1904c609894fe8cf30d5462540c39286030a281c5030cf131562ab930890a31de442847fba7361fea61ac1f529092f26376894497870fa49f64ba9841613dc2ca476b86a21e3436d876a93eb27d45be4ba7832e5fea404d8192f890eaec9a838e861f014c18783aa8533177474a418397ba2ed45b98bed10122f92071c0e30532060a596c0471bad1f1610794270f892c0e5dd8a071751296e3c9878f1a2d0776a9b81dc93eb2a3403e8b12927f465c2208ce092131cbc72e477b806a00842eb877b07a617ac431990325221cfc94b8677040e5ebcadf47bd878e567c3de890890470b4489547878a16601a3bec03f1d0119960f681e7037d188e7ef818b2085164e8a497f121cd0fc63bc8e211c250aae1e98f76834f069c83141b7815e164a0d3c1a703ea00a40ce81a9022e0aac0db8b031be2325c41183e4836f069c1118273034e582c155871b035207d40ce895103f606dc1f88117057e00a431186650efe1dc43bc893d05b61694354877d0032296c04884d1192e0f8c6fe8e870f0d1df6b0582ab0e3606dc1f881a9033a07d44ec80df02722cb46c784331ebe0f8c3c34665834e582c155871b035207d40ce895103f606dc014826f00ba374c498864b0b7e171430f86f90f1238743d346238352) (ReplayFast.packedGroup 6 0x18e46404491a0a212447bc44b39f0e3e143a48f4e88e7534413c446f8a3e5bec6ed4467841a3ea21f6d6810a4d01be60d8467187a1e7416e8a87040e2dcc19c85270c6601bc42b97bb0d56586a037c3ed00de306c1728c0d0dda1c5c38d87a309be5e4461d446796e6306c1f6806f05d6300c1728c0d0f261e84b4f8a370e421bb442586ab05ba2a1c19c852710ae24143a886252c8908e60238207119623343f487d702b2061e0eb86f0828f0404be1406f80de306a03cc6ab144101be16e8a87040e0fb4233835b10b2217442b87e90fb2214c48281470f4601bc613804712ca30dc28592fb01a230c403c8c2d00fe2c3410a923b0b5212ca03cc3ed0a16275c6ef8b0d105a30e4235949e80df0b74543814700de0e2461880af08ce081c1ad8857120a198c586885d0fb2034c03e8b7280df0fb40a382dd150e081c233835b10ae241442e8c370b7a04bc3318b0d07da143c42987f70df626bc4d882dd150e061c4cf806f00f230b4c3b87930ad630e40b18195293e1c9c2398239295e040c23792e7282e1b02331c3ed0a1e1e8c10a854b2476575461684b3987225c461e418787da143c16e8a87260a648458641479876051c2598c36828f0b745438c3b1c66309c103846706b6217444987d9119e21541f686eb0a1a2184a1b8147186262441d281f31366151c616978b1871051e2a08581069a0b74543820707da02bca3d92fb028e1eec0c395df26722c342a38c3d18722f0c9e0464d8cc621d2259c4eb2f2d119e19c8b7287db306c16e8a8707da02bc32643ed85ba2a1c1068c3f0f3212cc233871f18760fb41b18859121e22a43f48673078230c41c48c3709e21194b2d981727e61744c1b95c08c9b0b74233871f18762dcc3d28c3f0f322a1c326899509be5c74586464d85ba2a1c1068c3f0f3212cc233871f18760fb41b1885d11261f6442c890f069a19cc1e089af0d1219343318c310b0e02bc29180d308b60114020839324da30dc36c812f08ca605c45683990ba2566a344c4670e3e30ec3d286890c4a2dcc38f8c3b06720b74543820d187e1e64259836310ba1c94586899500fa4c144d080af0ace30e46188ddf18591c96233871f18761e9416e8a87041a12cc71193ef187225ec616471f938e12ce61f82f11835119e16e827887db306c16e8a87184e0e5461f42dd84e20b721efc61f06e90f0e17582e518910b765b9871f1c2609dc61e879d04120f7c16e93d51876215c48283c3185a57642e38541108630e21e1ce13041209dc61e93d510b623e442c88a90f4618d44c5978518621d9c32680bb2a0e119cc7d84df0726547c61b42dd9c260b7461697910786140461343df8672384a1e1c277187a18d4709820913165e44bdd8c3109d61934c7a8c3685bb0f0c16e8c268787384c280836085bb09dc61e8e1307860bac1728c03181a1bb44a582dd233e09ec319833918260fb42598b0d1b9e30c21e1ce1304ee30f43ce820906c621643f483df186e13ac1e18ed102021504ac1966716190f7e7098277187a1e74104836310b623e428683df1862194c6ee471f9c2609dc61e879d041230fc1788e371c7a17e42fa8df916e60d8c42e88cf0e3e518c61d471f9c2609dc61e879d04120bc41b18859078226bc4d880c9042e18cc19c872527c2168c3b88509186e1614861871f07ba194cc408c308e4b15042b5944118711c7e10482f106c6216445487e910aa0d3427886d908ca04bc9f9965b11b21ab46f980370e4a1c7a6fcce37185a38e461d8e13187e0bc413b8c3d0f3a08245b9863506c64ed442c864d0ca622a46188df92db262024e3c9c72f2d38f67098c3f04ee30f471e8c3b138e1c5271ece37187e384c1788277187a1e74104836310b2216c48788f9302e4e946fc4e39987e384c13b8c3d0f3a0bc4104836310ba233ca314e379c2630fc13b8c3d184e17ec28287149c5718cc70fc3392f751ae664986b91b350c9e19397889c2b18cc9d14e1384e2306a705d51906b137e66fc838904e230c26fcc271186d372628495068e5f372439797b720fd37be8258f45029645c26f0cb9f164b2c945534dd584f219b6336826e9ba72efc5de8a27171d37263978e5d20fe12548404d7d9d7a11220f4c1e91af937160f48e949b7b07a4c774db583d255c2202c1e9080912260f484889b6707a491b4db183d240fa6d6c1e922b536ae0f491549a6307a4a5e46a583d21a92636c1e92b39316e0f48f2696ab07a47c84b4783d234c215ac1e905692cbe0f48b2e8a5b07a42964aad83d22ab255fc1e9157d28760f48a1c967307a48b44ac383d24182428c1e910a1295e0f48b3894ab07a49bd40f983d203e2527c1e930e129360f491bc8a6b07a429a41a383d2068a2c6c1e90b19292e0f4952e949307a48344a4783d2598a522c1e92715290e0f49016946b07a46364a2383d2288a06fc1e901bd17be0f485ee8c1f07a4307437583d20dd2518c1e916a928be0f48a56945707a452a4a1383d229324a1c1e9149524de0f48a488f1307a4523478383d229123bec1e914851d560f487548ef707a451a44e983d228c226ac1e9126d0fbe0f48a2a879707a43c441fb83d207ea0f8c3d5079506a65618bc500fa2d1a0cec1e9033a5b540d480de836f250c0db83e72c320b04015980507de07c402e827101b2091cc8a81eb0ef907c60db894315c6))) (q (ReplayFast.packedGroup 6 0x30c37d8757166d030e1328b37018609fc58f82e52f2d09fe13280c3166e5e5cbc882eb0636202c5018b1484cb43f4061cb5b16ae09fc13b8a6504ca2d0c3248b4f008e02bc0618b370f261eea324c0c30f4616a40f398832626185482e40c384ca1e8c13b8a65040e2d0c02384df0a162d4c097819b169e4c4c34a85df262619242e2861501851a5613b8a65040e2d0c02384df025e066c5a795852625099613b8a6504e62c240568053166e143cc2a8541040e1e8c6fa833910aa15ec412869504ca1d94b5a469580a608bc1188b2b2bc24eac1a582bd0e35199e5328b590f3a148c5a7427f96b62d5c34a96e916862d6459b877505ca2c7cc7d8b5309de04bc1758b1504e22c243338b4f01661d8413f477596b25ba45a18b371432217444998fb16a609c47048b0920da2d3a34acb5716b62d6453287751686143c59b87a312da25bc4d194c516a62c7c1728a1910b222a442094990c8e1a542728b508d2b45bc4e986e322e217a434a862f0c4e55ca3bac7b5166e1e743f18b090eea2c7c75184fb16a11dd659b97d30dda0b7c3ba8b53024e2c5427782eb0bf91f8e0238b370f3a02b43ddc15f05ca531458f47b5808e2cdc104879d09be142c7518b53163e04bc2fe82eb162a1dd458488bf0fae216c50093d5050a202a3bacb37140209ec1428b2b1016135cbf68855169e212450a91488ed718cc84c475784122d6c178979910b2243c3b58b430bf61d5a3b5cb5b05e22d4427e8e5b16a61da6284915e8eaf1d5c5a847618c66014a0e3c4852a32071a3a8c10d02222c4a39ec69d058663aa392c27716460b9459f471f97f25e445de470396fa18cc63c46bb8132024435d46c18d5e2df235dc2910031188e3cc8466879f188c1e883cf1f25188e8fa83d51ec50f165418a73078a29fa20ecb392771105e20b841c8b0f131c7b445858c4645822c1ca5115e1160613482468ad302b43e24473b10211ca02bc0570ed5075602b81d485cf015c173452d80ae1cf2283c057266912ae02b946c894b015cc6a40e180ae0382250c0572a6111d602b88da83c3015c0f0443180ae1eea213c0570ffd109602b892c883f015c494441b80ae236220cd0252f0d0fde241890709010fd635d919c87e7137c38d8e86878b1b6c174820b1c4e29ea1d1c255222d0e764ca81d314090e0e1c18b490aca353a1c1c5572b210dee34c860e85ef068c1a441df87ba50ca02bc0571b7e582c72c81491c05076e34d9916839f0b2c365418badc20dd462b41258ada05cc10a81be82470b1cc25405782463b346f1812500ae062c75781cf1d0a12c438f41cf8246378c4af81248317126424e8e850eea380a02bc1250246378c02b895f1d09015e09281231bc6015c7628ecd1b7e00842ea81cf03160e0c43192af07e638c474f418b805610640c541cf8376076a0c5d3b91d3d049675d80571d8a1d1c766412380ae3b3476281230e8e3aea091cecd00ae3b140c58eaf039e3ad42c38123024a3a1417b8df10ee63a7c1e08e9907ee3b04c39887e824b062c75781cf1d6a175403685830b0a16041bb842725b212c4392886310d214acc7b87ab105e23c46c4987d1b2239142638389055a1f8ca9c8e99024a3532091cecd00ae3b140c58eaf1c06048c0edc7491ce1073e0e78e85084e12941bd8ec0839f062c75785870b0a160417b8e9f07ee220c45a8df107821d2473881231c0612a42128506824703cc091418b83163a140e78e9f0e8e3aec2178c96839f062c742858707ee220c43f87b510e211d42478eb51be23b041e083dd073a3a620c5c02503bd04961748505039e076c3b0858503160494a7c95450fd9077e213985c8317161c2c283a280af3b340ef83c500ae3a146f183c10bb2226c0c58e9e80af0f141e081df00ae0f746f18ec11d320e744398881192e105421883f51d3d015e1e281df1d9a160c2c08de31d6a015c20a843108760e1c74f8ebb07ea128444187b5118611d420f85691d5e618470140579d6a17741e28ecd05323a7c20d8057084b1c0c72c4057878216142c0850711624abc02b95d31c59106e254962b1c050f163608e85084a3b342ec8831083612ac75d87511c0610944188ecd0bb2106c24c889b0ed23abc29683c51b7254f2296c6870d0a14b41e2cec1078a3a62418c1df1bc51da621286c103be1da4766437b8b0a160437f83cf0a0e22cc1bd47699bc63a1475a85d9094a106a212c4251d3d1d46360842503be1c94766441f8b06160420f98588e4b378c74f8e850bb212c420d46c1884a077c76685dd1bc63a7c36095471d751b062c18581083e0fd444188c330fe380c2579858884b077c7668de303162bb4742418b8c2a062c75d84351965062e2c185811062109425588690e96230c7388569031657bc701441b88360fd443e8e8c8b5f17642d741df9d9a077c5bc86c08e3f383470146c18c8e105421c8441087e38b474f8e851d76015c957886325b21d2c70195ef1ce1077ea6182730c4a01b462586c103be017430b9373144a00acc3341df8ed2161c0e781df0ec2160456993331b051b06a618c4b00da18943b485870b06073c0ef87610e3e191c21c92bb0d822b449998d808e3f09cca6146c1b0321ce462593db29da5682344c0250bae56e21f9c41907e50b5616a89188cc71e8cb644639a63a5e448c144a3809e128a2ded3ad1712) (q (ReplayFast.packedGroup 6 0xb9c69c8aa70f2215a20fbc649300a016c21f809b04e6549c13b87c70bca0ae40d787732c8a539c13b922b23ca5a249c984e90d51026e0158277244a4b2c04d943b00b6615cb22409b805609dc04d805f032e028491292cb0c92069c02d85e530ae10f413994e72c8a525c18b866b20a22b2c0fb83dd20ae46948f2851d27261e942d385090b8a07942418f9d226a0d641738b9f0e56125c11890ea83ef17940fb4acbb0aa2b0e28e91a4950f0c6ca6d8e2e86670ccc1988052862364a41884a73a0123ee48024a6b8a96047a000c2a700011a56272869484cb13bc13241398272470a4c9c0091325287e10d8a1e8ddf1bbc577496f800e25ba2c0c0610b010a46009829094cb0b14163907e923f1b2c48f40e3843a2be2026c04d01c507562a681d494a300148ba452d8cee14b2523c28505b528b66d68eda811309540444a258b763c5a50ac0af1af5281614282d891e323c4565469786ea1b1a1bdc69706f5276e1a489451b7a0b324ebc8110ef24fb24e3d003151d26e645888db010a29c24d9cd7517b526c63188561134f60fcbdd457d8afa392c0e989a7119117f6023908f03ae17f22a8c5610aa124a649480c28f67394c19d947d0f6526be1a182050abe18cc70a876527f5268636a841a8087010c055815e933f143c035499d8a1201aa4cacbb117b62f5472d8bd292df004c02e868c92db5f7cb2590c6926f185c7618248925b62fcab749298aca154c6b5491985d62d02067c7a3019d218e2db85bf21c9203e28595108ffb319ca4f8b10894f129c8af47b1823e084c51746e98f421ba213fc825109209fa299c53307951a7e2ef8ed48c1f0eec28683be8a931bb44a7440d825e05aa205c40b21da1032273c69f0c1d0df61b988d4810f0d9c01187b10f521f2c4318087008e0df2251c0c90946021a1bfc3d30042175c407929710d6237c1bf86351c850d5e1b5835686831e4428082a10682011ca1195f51d622494b1d87fd119a01b4b7982eb1766014c3eb8b8f0de21bb40eb80ad17ea2db4080866f05be4164be1961714010d063c8820b0a020a841a082e105d62e3c53a89290a922ec41388b6d09ce2ecc6e78053069643d408589da89cf139cb754341841614042c889193042375c1a08bb10a9318c47a8827116d90d06280820b2ca2231c44598210682014c3c882a1078224b45dc85472d4a1524b4e8bb7171e373c70d913c925b05cc2b7898f2a3604041a3938127ba4f6c0eb94871765246648c8929977a09dc53a4919ad2e2462492c501047257d248cca7b04ee2faa3ddd3170f75099e5e58267175d17265f68be9170617245cb49118f321e545de41c1842a15c40e049078f1a595c3a9422dad364caa000c82f252e0b446268001045923c66b18b4d1cfa3592474c01d0f521f24b1a4357803a173c1ab45af8e0216ba46dc07f0102014a46cd1492e51230e33e932f133922d6a678c589167194c32a82dd16162dc460c936b186521feaad887f0ca626da3a8c11f20861d4496048b18186400402948ad85620abc83f489babda249a1b9c6d50e461ab43c6841b1d8d06ae82483732031067e0cf81ab03f5226628589d6833759ec4ed40f584e2546464c8c6b15322e2407a819b113231e20cdc12f008e13bc19c891c81eb2e2454c9519193204bc63582091e9210ac3768a0101d21e4c6fa889901ea217463c88cf008e13bcafa819b193e322c3d1866f229228dc3528739126d2266635951911322204215834f193e3b9464948998dda220421546b58d6a33f239acd65008e2ba2208c41131e614cc39a8e9691075b540df4881992631ac72d8c9881f703ecb54487f999234e45cf97a52ab521f683c916102923dea2f7d69b22cd0c6652381af1585074687196d680d70f947b983e700d6615421d895c80d721f413c81d110fa205c13c887f0bde248c2d085a31c3a55943b7876d03c6079c323964b2fbe0d2423c806b070e3cdc18c86a7281121fe43e82792c965f7c62b84ff1e6d17be43e80170f46339451098150bde185c79b487d87ce625c21d8c8c90e71ddcb304783943a1e0ca914757945a1594535472b8eae1caa247cdff090a0b32245c48b2462123c9224869a75e0b6a3e3c02d0f8d0166047805d00b23752421d1a910631d1c8d2480ba0fa45940a48f7e8fff065c965868c8fdb2264ae04781858e1e023f1cc570d0a1a1c63647bb823e41fa122c5672e9a394a0bcc66b21ea05e4b6985cb048a51623dacbe305e22eca3bac5e314951d8619c920c8eaf0bc4488472b994e33a234ac12f2cdd199e63082e119591926c25805a81270694049808d1262290a173c8e905e2302a13fc161046226e2132c12f040e011c0cd40c3966e030c1328b531cb62d42132c27f04ee29941328b4301860e5459b427f966e030c178879904120d8c1328b430a0a43745ac42658186099413f8b5684cb1424173968703ca4d4c0f187a5166e099410480c30f320bc41b18855104a21644208389169e299413983e71612014c492822f04622cac32496450bba2c12324c0c306320c5c13d8e2529ba2c7a173cb3704ca0824061879905e20d8c42d88f910ba224c5328389169e02bc25d896d12de2d64333865329ee4facb038ddb08ce182c2fa85f907265514028966510e621c458f888111ae1cac173426584ca2d5c061827f93122cda132c27716b2) (ReplayFast.packedGroup 6 0x1c2e0898bd90ab6210a36bc64117fa014c36ac2150a891b4e2b08bea8407396c5de4113977a080c5fc86d30636044c42182eb05ca2e245ce832314062eaa089c20302262fe2369c07917e2080c5fc84eb0e3d0d7e5de807917e213ac8c7934e8407080c5e6864117fa152cc008053231e2ef42b5835f17ed19065de807917e2396c5f54203840601e45f8854b17fa3aa45de420380f22fc40298bbd231e3aa45fe835f17ee377c2e3820286bf1e4c0ff928510ba214c42c88a900f22fc40ec8bea84072a041328be083372194bee41138aae2faa03cc07917f2044c5fe820b03362fac2258e27173a1b4cb0a419b82262ff4174819a82770bc409686410b8636a4a7c91731be5044e03c811317f2080c5de835f24a20bac09d8b8910722eac19194d317d50d7e5fc8e331799080e03c811315022fe45e685010f222ef4751819baa322e72089cbeb0dd601e45fc84f713461db45de871f2f2e0c6c19a832305ca22c2071c2e91bb101e65de820917d601e419a832317122eac0718bfd05e213f435b8e6d0db6080a071c1130173085428597d680f3044c3c98209250a216442b890f120a02e4071819b17fa1e8c91d8bf700f228220cdc2f106be13f48dc40e381721e4c104928510ae241442c890f09be142c5fe82f1239502e6089879304124a1442a882510b2243c10a899b0a9a15845fb8bd902e6377c44c8be117fa0bc427e86b72d9e1c2c2e187630daa1b5c5ce85430276173c0fd80e32c1a2dd405c8a812fd214241ca8bcc8227014c5de918f1ca621743fb8113173a0b940cd8bf917d65c44aee8bfd09be13ec3d18bcd1b922a042b28053021a5a3c0ca8bf7106a15acc3b419b8abe210a089c053177a394c42b890510aa212442e87f7231e2fac08996850696066a101d6851739044e0298565177a1e4c8c7820317560d2439491cf0226399c3a9810114362e224c6c27b050a399c5d548b1973a2e24b8f8baa909711ac236806317ed210e76884f717d504c6a4c89d301d604c241cc2f105ca2ff48cf8b9c906b236c03e8bd8905322c44dc89c6901b1054323893288c311843e3c77f0ee21f162ef8a4c8e8762bc4d9470fa36a18c45e946e9894223ca324ce53291a4f9a300c3fd319907660ec87630d2916b664b83e08acf159caf1833b28fd10262df84088ad3210c8d5448b8916385a279cf9d2a320794a24851289d359cc37444dd845e45221d1c2b1054e43641d18fcc85ef494c79a4281b0960f9a0fbcd971af2581c69341df85ca3352063d4f524ba457a04dc09b0ce6016c32480c703be07dc14082c5058e0ae417b83c11f9e13cc2e784dd0ad2494c2d6428183ee088c110838f0542088c110809b0ce60f0482b82811e023bb477885cf1c86237c41784e90e923c0a274d1c52ac63bbc4fe8ef885030f0411184e909e6173c140814920fe1d248284281878208848e28569050216b60a48f988ad305247cd44f382923eba274c2cb299e3f5c2e784dd0e923edc9298fcc89bb3f14895828185a253a20fbc09b2039077e063864903ee491c11082812c86471482b94e703be469a140cf7d0502052483d4281844657b4124d1a70e9249220fbc0c70c9208840fb82492c864714a7390571efe077c7a642499f023c6c2f586730e0217442ff88df00023dfc79782b90e923d320fbc0c70c9207dc124814920620b2c8674249818e05240fb864904920b148184249a56e43320fbc0c70c92088c33985eb03ee1c042e885ff11be00040a482490502533c828874920f90a0689487492225092616282b9207907de06386490542088c110805b0ce6092416382b914ca44ac07282d12b7e07dc40685ad106a0a02124c05b0c92088411180c704924f9402d86490442088c06382490ce6173c0a4905104ae0bdc1e0905729d20b3c5cf42f7844608841c7428384ae2632124c6730596533c89582d12496173c0fbc74329d1077e16d8257173d031e3248223018e0b2caf68af6818f016c1398649018e37c464b94e7082a415c1e082a104460884339904303be45940fb91350572459c2ea8f3d214a458c8868283029617ac721868f05ea457c30088df0ee6437c8a982490c12287a141d167214a458c88685d51c8603943478839050507de821809b0636062412b82cd00a6325c0e297c3193a15bc35381f73236457a0fbcc970ee60bda0efcc972c8a539c04d9643238a37ecab18ec304923f1c0fb81df226a19acbe182f789ba58920fbd15f2c521e949f784f32269031e7ef809b92ba192404d87a116f23d2a04dc273018e026c0488c9d0c9200ac13b81a700da016c11187c7087e10f4a739645232e471c9f682f709be363ca04956303ed0bde4a2822309d2457c3b98eb30a32243473586c709ba07de35382cc818f026c0488c9d0c9200ac13b806d300a06bc1a2805b0bca10fc13994e7109625140fb80c71b1e13a48af40c7a86a192c38782f701be031c981838e83ef026c0dd827700b61f1c21f964527da0244015864929ce2514c02884b193a069c6e182732a4e179415c8345035e50d418d806d0ce6137c0fb801901be48ac8f293930d52120c62280a709d2410c8b287c5105215a41ad8cd9188236146d28cfb10ba04b4b8945698f1a459c79e916322a6119c2b448299a4e31548b047c5a08609dc339879122ce3cf48b191530f8a15a62ea882889d3)))) (q (q (ReplayFast.packedGroup 6 0x15bc72f8b330c964ce4a4b40cd9a5215fc0668ddf14290c1e03f856683930b74694833305e20bac6cd8c930ec62d8c1838d7b109a072467b476385d6324c1788d9b04121afc67b831f046237d442a88492d3209ec5004307866634a43768e7304120b748998df510ba21544678849289633dcb4283071b2e367497c42fd841a03248f982f105d6366c64982790dda5af416f8079140207cc13d828519ee0c7c3ad826f045e0bf46fa475ba78a24f238cc75b0eca1a0232bc793069a605cb2d84650db21744acc85e90d5a237c3d787ab11aa0d94468865708491c3e21c80a08d4b2a0c72d8a7c88c30e94230435f898e0d7a08ad0511fde466c8d281152341193670288f51e1212c4257892b11ea3d8478445a98bd608d22c3c06b0a1e005a290c55727291366352914888d347441a4430189ca41da0a3c11f18a6410a078c0f11ade0c04387864722c903c61808bd308d2343c139806f04ee2b3410684d91ace03c47118ca130a635ac2a086252bfd03c668781471a7a35b407897970c9a277226cc277159a343c10681471a7a136456c82150b525a1c7118d7109be35a46b587991c9e04bc36c852089b309dc56680ad1a1e051c69e8d6d01e21e7cbcb815f13ba3a94b7a890888d309dc566830117a6030c26c82011a1e5f041ad885d0fb239fc2c343019a1e2f4c0a38d3d05ca0bc46628d7106721bb41a78d6d2ac254644ee4147878211a438c8d0f08d22b3402387631ade1e740a380c327ea2f4a0a3c469159a011c3b18d6f1a1e1e743d981471d46331437686bf19e2294c26b87292fda217442a8d670fb2212437888bf03a601bc180866f045e41620a3d011028d1ece0a38469159a1d8c6b78d0f18fa0bac2fe84ef09fe35a2234cbd31a1e08243b18d6f05ba19543878e1e828f1d8c6b78d6d04160f049308147159a0b743878f50828f1d8c6b78d6d01e2343c1e0846905ca331437692612ac20c6c3cd88c1119a1f5c46587e90416011c75886f100da075c0aa87b3028e0b7a3d9d7c117a51d8e6878277159a081c023827300de2f4c45f87d710b637d2234cd6d24c25e5a030c06100d211a2322c7630c8a3fe23bad04f069108b611687ba8ec7191487743c7878e35dc79943c7878e0f4c88f47538bc60b04b07457da562159403e968e8abf157c2be471f82c61eca385c1010249187e1048a0d1c9d161e139806e896b194c3cd94aa893f146424f40658c3e01921aec56b0b410a7e3bc876d0ee909867f482572281060e78391c082ff19acaf990f4801709dc6dc8c8d0016315c14f956507ce0f8438f843902fe4f6cc31839309be023c04a809700da5f7c62586250bbe3024a6498cf04e210240f181ed1d0234c452884930a26060cc4e93e104c21e2c3b7881f10422514454885b06b20d74695965b1a451026a1d922882ff323413b800b18ae0a7cab283e107ce025421c8db92fbe177c60494c9319e161c04b8349011e025406c80db1b660b344ed80f902fe296214fc71f04ee323414f8445062f1854a53429f991a4fa438f827718961774a64829f08125364a1d429f991a09dc38f870b0bba612c25a83872fbe5b343358317053e2b0a18bc71f191a5b3413b94c900160c5c8d2821727c225a43b7894f226a2c742b283588e1732349f4871f04ee312c38585dd070e4744a6491ef05721b5a385c27700165f7c385471f84ee002cbef8c8d08761104385c3e707c20a7c28987a709961f12377ca3d1921161e1f086ef0b0e5982377cc8d088215ac9f4906f107d0a7e4ce821726fd002e2ef8c8d053e0f841c3800b18111b5e1a58e352c22560a005cc8d053e0f84005918b096a267c18bcc8d07c210fc9f48cf30876312cba58409145a0c5c28e866b2349102693295ed2b050a7e13b8db90c861854c67800b0e36158c4cf97df191a312c3078409000a003ca6c98690a92302414f834913c61b5a14fc2cd053e578436bc5770da7147443e400b933e09dc6dc97df191a312c2ed853531a65b841ba83e7087610fc9f4800b058e1fc4914851d0cd644ec8f08f528c830e1c37795328ac7143438d44b584ee1774ab2881708764fa48c04317862e5f347a343b989160d621afc3b707721704c2f4203841256ca089c277291d03c66878d71131235b206bc0f1299501e606b820300f22fc45f58bbd06be13941a7850f0dda57ac8af40d781ae06040898333150220d40508beb021a2f645e68379008e3bccbed8eea866701e45f880d703022fac5de8333096a2e22199c33312d512d65f58bbd01ae01e45f884e5096a246caee44b582262f645f5820306be5ba45e6837904e22ef40898bd901ae2fac2b1810d00f22fc42728e530f66216442a8161114221245d584b5131a212a1afc11317b2035c5f5856303020d7c5fc420397d601e45f8820317f9035e5de811317b21b4c5f5805301ae19045fe82eb17120b945ce86bf17560c8c3c98209250a2174429807917e213949a78bf90f46628c7308bf68d7f0d1450140d78412014c0898bd900f22fc409787930e16035c1b18bf910b2217442b88a110a624145f5981f0ac207d4080811117120bfc5d58345314a2fdc393846d305e3ff429242ff8e520bfa06bc6ab0412014c03c8bf1025e1e4c1b1885910ba22a4429870b17f21b5c5f5981f0a8215b435f81f517ee2e24080849d2d5e035c5d589791739) (q (ReplayFast.packedGroup 6 0x3360148d270f3a2b6c3ae885d11261bec0fb8d7909c2148c6ed85cf12f901ee66680291a4e1e7464882eb0eba215c40e885910822154372949904f6349c3ce834d0dde03346c8807b27550336393841b0ca635e48a4807b845e2fa4021c63304b5000e0148d2717d203346488adb041a0cc49ea885b11f2215c482885d0fb221643f48d4f0f3a28e451d82eb008e1bc4021881503ae02a403d8153020a000cc6183ed1bba174435985f70c9e2012066cbe91a9e00a456d8d270f3a011c9fa8b6102e20d1435f8ccd2efa3a8c319833909be44fcc9a91ee817f1aac22b4029816e2d8c0148add00f201f405f81090f4634a408c850f15fe531435591f30afe457c3c980cd06ba052c3ac80f0823334a405b8b6300522b7403c8d51008e1e4c9fa41099b2e02dc5b1802915ba157c03c40bf816e2d8c0148add00f202fc2af8d96817f02dc5b180790686366c0148add00fa28fc5208d290afe149c178885910ba217c454890f0fee02fc67b8739019a011c02081091aa2195c12281991b1a03c42a08509292e54549ed8e7509a2100c32083e6819b00a456e8d290a4e21743ec80b716c601f410086d1019a074c18380f0821301e40148add1a52149c42c890f1152217c6cd82f1147e290402380410296354432b87691b1902fe0148add1a52149c42e87d90fee02dc5b1807d0afe0d0c10081611352064407880cd1bbe04fc4f38d7a816f34a43c9802915ba083405b8d510212365c05f88c08213046464980291a5202dc6a88add008e1e4c0848d8d09de04bc09486bf19ee0c8c17e9424825302dc6a884ef005234a456e87931d46333a084c0b9005234a405b8d5102122b7208cc0291a5202dc6a88add0f26538c175885910ba1fa446789652bea36346cb80b902130e546cd40bf91a6217c6fa8bea816f02dc6cb80bf0f4634a46cd82f1005202dc6cb8add040e0f0451f8a4100f2149c42c885f0fd222a448781092fd214246c686570082506a084c02915ba34a403c83390f2603c48da8081279d02fe69480b71b2e00a456e820727de03c403c8339236a53847308d92816f00a46948add0b220bf44c497971b360b0c6ce40b1a7be09e2041c20f1182050c5fa40778f22156c3fc402997d6072469480b1041201dc041802901e25ba46cd8df512f621646c988a90ada398423d876d1b1a5b9471040b19b2e00a43cf4077839234a45b1802901e201dc6c680b1016e365c6ce897e816f020cb748d9b2bc6216445496d907c902c603b8d8d025e2d8c0ff8083005203c426f8079066e0d6c48e885910ba1fa448788cf02ae042405b8d972dd2366c3cc80b0816f15749b640b18192119430f98170ba2441a03bcb63005203c403b8d970aba24d203bcb63010600a423d96e9071215042bd8d7b067607fc01480f11b36488c42e87f700ee2154412885910820b7432e87931482583411780b119ee0c841938a0715ea128408481288163366c9d5827b1c4a54646674083805203c40e48d29010627546cb98fb039234a43c98d511b1a13bc09781f5020208241b18083005203c44ea8d970f46215c40e80790c8e46d44bd8339227e364cbd98b631d3a0492041cd291aa2366c0418ea91b19020eb358d9b1a521e4c10481c91aa200a41b188590fd2243ca8c8ccf308e36a42e183d30d56325c79f40298106084c04b802902e615bc0e1898f05ba01e469482091bea215441280b119ee0d1cbd18993023235ec05f83fd13ad02c642e88930ade0b749ee93db1af60fa4a904083805201e4694820905ba098c5b18df510ba21544678849289633dc05898f127b615ac6cb808325f102c601482dd00f22d8c69482091bea2154424944b19ee05f439c8859108257849d594dd04f6333c8f98e251b36171cb9a80839b2e367428080b71aa100a60148d9316c6058c6948079066e0b741048353147e15fc6fa86490aa6020c42e885528821fdc412825526c6583408181ef025602c40f040299b2601e46948213012e05340148d5104fe33dc809920b072e040418d8c93070a198c6cb85010a8e631a1c2c2091bea216441e8c9305d61ae415b427f84120b7418f9407109221549f84029829a025c1098d9300f234a416e800b12d24c6c0148d7b2f5a33da0a6c0791a5215042b88d97067250da014c09726ce112401484131d7a18841cb86d72d9902de13f80b7029a10dc6798385039307248f940b785ba01e4694827f07d218046bd80b30cba150405b847b16c6365c19b9659297d0e162b7856b0a565cd426f99111f1109fe5f58d2904120b743008d7b04fe15bc5b1884d1bea33dc42a873902fa2094b06822f2876578213fcd2905ba18046bd80b3016e11ec9ed8b631662365c67b94bf04fe21520a6c0b708f605341c2447b8a12625a0a6c0b7029a34a45b18d9726da231cb9a884908f5053600584df312e3e24375814d0ace00a46e0414d829a052c7a145679e2205448214385823e59ec83c40b78016084c06e8097131e397c4b481f3016e113432096d50c0e0e141ee90f688f747cc96e968504f6399c67b42c38a1a0b0c8af951923e50b0e27f8d970ac634a43b1847b0ace47cc0a6807925ba626c19c82c320a1159e2b184ff1b2e1d8c23d85670f3f275407845678a1a3fcc6c982210acd11ee3558c9331924f0c17580f12bfa11ec6c947638a1a158c2f083e68acf) (ReplayFast.packedGroup 6 0x18fc26f83e707ca0a64ab2843b070e363cb17893b08fe19e42c68a3121d23c82294c0270b51141e1728b2089a3280429444b987a6022a245ccb10962351223dd519090a280222cd519090a52b499f41438286410a22bc5d70ba6491a22ac38b1efd114e68e859888a300bc3d84403a1ea05c423143fd847e36c21fcc2771a6e09dc1788da687372cc43c8859b2f22231c59f8ce71092399a1bdc10d113d0c9e193904086db18c461140fb899207ec07d85c507d50ca61659318864f18cc92c431d9a920bc467f424989ee03c20e7c5cf003e3ab20c2c50521ba28620a2c79d12222efa07ed8c90e2d020e023808280630e5c19b808b028a00c406b82492351035e8d383c10bba44d4b0594cf01f900c60458397066e00c406b85dd2c56002cab2960b09d2612ca67896d2c9636e413c861b1a4a19aa06bc145030a00c41cb850f0116137c19b8101070a1aac2f09385039e035c08f85b32d9a0c741948dc30f2238fa0e7c2cb070900c60a28031039e0e12018c08b030a0cdc1cb8145002f1794a6795f1192e582cc28956500160f7401880170c7a1a1c3428273064e1ddc31d866b21d249cc93d803f19950c9e76189370cd6332c93d800d064d076e2ee86c706f6315a0c2c14501160cdc1cb81db030a0926b058385106246aa0edc5dd299e582c38d960b0492559414c800b00d617740188fa107ca03cc2458bed1b322b7c2af8b6513de49ec4f582d903b503ce07998e3267d092614c806b0bba17146dc8fa10d0e1a148728a2504921e0c245424993d6076e1ac9160830b46a4b058384828b022cb168145030a48f47bf815122c906160458337072e0514b0581db030a09243a4815122cd09260a8913483b758b418380310bc20e4439e81db0b9e3cbc7ba860b1eea0dac10f83c1322e0b2c34586cb0df655cc2f58f1a83b758b492382491efa58b492380310bc24e14ab4873d072210548d3901d224e487412b821f06d6014416581db246603ac4748035219506168d18749247d0516b05808b066e0e5c1fe839b0e920f7426f962d0a820f040188101060e3b2492492050b9e100c9c498df07221054810922122ce051437e897d0dca121c86741458c1601443f6845308a2007412b87450e821d2420d841f113a22e425c81451322182c2f483690b9e0db446a4145803a00dc3df87c9009255ac1038145030a141a1b6c03706d24abc3d4836d23120fe2201c5e501150e6e1fe83dd0782469c8c983690bd2100c2f280310722466c30584550736444a22ad1ab234e173c10f868f15d655ca201c5e906d2173c01885e10e7a0e44889919b043e182c16585e10d961b3c37d868b2ae50ff6b1683c1248e58b42f2960b299e459492590cd24a644a21cdc2bf01ad0e5e6f8808a870b3d74853435d8aa224a219bcdcb01150c9e939803f2da90c866ff986913050c1e7bf96f91e990bbe994869685775acc42c890f0b8508ee00580168117016c8a282ef011608ec15d911b064e416cb0582c52bde33cc8ef91dd05b242ec1538c5105a218cc5bb42bb85de022c11d82bb064e416a15dc02f057508ee0458fff05de4514193905b2c1657b416295ef23b63d6c8ef8f3f0b76477485d830722362484b9d9653059e43c417a95bf253608ea183c27b05a20a9c929842b1402011c544408b85de4514476808a85df46141778fff064e416cb0591df0e96153c8ec42fd834e00ac49081e902350bbe03682fd23ba3d6c98a85df228a4614177805b23b60c848ef8f3f064e416ca67911b2176000416887c9108a0bcc19d8306864f3d6c0a4914486434514b05808a860f592c32390f1082a308217ed145230a022cb05874923bd0bbe15882af23be582c82d42dd8aee1cba161c77d3061062e29a85db031509fe13b95b084db0dac7004245a49248cc24e907a83ef2c048fe41ef9e9a3c347bf82831ded07263108454838742c40d5d0cd0e92433a0c8cf5505de24620b0c1eb03da27c20a9c5c50d321a74761414d8c62156c8df41098d9a2c6c08441439fbe062489a412b841a084453f412980be61e208cc1ab208504268728c4280f7194c03d40cda5023dfa058d3e51efd022e7ad814920b501ee3ca86808087105493c93008007349c0018cf515b600a45f4863309c2603c6bc400380062d8456d8d2700520ceca1580f117d218ccc6d84e11b2202c46bc40039a4e000c19c8be88007010c1a28adb1a4e083401493d510ae2414001841512e218c46c887392dbe191cbbe913e80072b6c693820d00524f54021800301e201ec6bc80af15b6349c106802927aa216c47c885d11261f64021818100061e7437d80cd01e201ec6bc940f01aa194c2708ddb08b2014400e86810b9e56f447287cd0c66022a066c79d287a2fa203dcadb17d22154412885910820d14106807b045e09b499283a7074a0ea40378d8b047e0904b6a89c9059a09ec1428ccd2efa526203dc345300605d439087790a721dac2a097fe808709e46488d27066a01ec0148d270f3a2b6c64882eb0eba21744498855041a0d3451c8a3b0df60334097804303ee35e4329865f09c25f8405785231bb611641cd85cf00a2007421895bd11be4abc3d4816707f1010e6938c9105d600a43ce875d10ae2074062866f04de2fa41178043005103360018d8b019a1434714407b9a4e3244175800300f6362c5f483313016))) (q (ReplayFast.packedGroup 6 0x137c05986ab02460b048fc8a012e661c9492c85590f220dea059cdf107ba023c28684df04ee0cccb74822303e204dc138967306de620407f846b08f6121492c82cd04160c6cbc88c1f196a334c6978d1f06a6274c05988ab115e109c415815d2c1a5e8c11793fd19cd03fe0478277231637c40148221044604dc74592d7072233cc9f4853f048e084c12780ff1c21091eb74857683e304dc08980c922ca3cf48b1904303e2007c2e7814b22be441c3b99152826f09dc0478217026e612c62881f0826f09dc199808f042e24840898271058a04dc0ce8cf327d215a47e4419d986a36cc046819d0b59085e0748a0105fa33ca09bc277011e582c2b981f1072e044c15f82c5140256046589323060e1d241c5411384ee0ccc047800b1896177c089918b03fa04dc49095ed0ae60c4c0f895812d064c8c1288b3104fe13a209bc00b0b8e002c6f8813683fb09dc323894b01d104de0458113001609dc0478029091614dc23d9580822709dc047960b0f9e1c4c38887c4811f163413b8589125a556c10b811309ce04dc968802d11d6023c4a293d90efe1bd428a8e9102ed044e13b8589125a556c10b811304e2163409b80db03fa252c64b41fd850e1e2450282df1292091c32c8977275d04de13b8589125a556c143821700662504a8c8cf31c225e7c16c8a0503fa084c1fc8da1026d085e13b85892ab624b408982710b1a0884a8c82871282085c1f384df00ce33cc708979f05b228140fe821307f204de13d839a80cf09dc14382210116019c09b894b12625bdcc74805f10d261ec1428b31083b3c2c896406781b60f84143951904e209dc521878905b23e7416f848f0582151c5d293af2922019c3828028842f09dc49682212ab6139c6fe8ae31c36145c10b979f0b1e47fc06b89310ede4ebc20e85a68b1307c41bb85c70782044c79e9165019242948b185cf20ca007c018904283e316cc85241138016163413b85cd2ab6139cbdc811305461a7c6fe85891c35044e13b85cd125a0884aad82871282002c2c68cf303e23844bcf8a0504f607f410983f902260e6a2e6c00b0b8f42946f885b3a2c63cf4064808b2e620084b1f4599af9e45922c6c5cd04ee03242f2808b044624b4b988f3d298e458a2bfc557155515ee03189628ae71794c3f42a380160a8a2b4ca2d245d159e5dd8bbf1ed62ed22aed03b1f5a095484a4551ae7661ea039c073213d153e18d866b21ea5c7c19e8b9e82331b24acb81188a8f0c2c5154537b25a126425890748a430e142b4417782ee5d2215ec2bd2c2d140e527834886ff0dfcae1431d863a258a279c933089a03c2274c4f31dee3f7c0a48fa509d20ddc8108fdf203a59d47de802f24a60fec7e944f39dee3f7c0a4960b1f4913a60188fa51dee05247ef44c3802e191a23fc0170bbe57a220fc0171d25097e03680cb037e05740f0406389ce0c74a0984e90f2a305432a835308fe330c750863309e63374b4282852dbe340c59a8cd10db213c409785031a0e018c68287270aa64e3420f4063a82613a436c806302fa4eac235822f31e2130c29e88a70ad6207412f958689e70c7417884e9982a139c32a8d0b041238aa23fc31d19861ddc523847e89cf026cba3447f982a504c390809b08fe5d1c1788ea119b911fe6858d651856209c677431d99865af418e8223044224f423f97c8863b330c1438243063a123e4a482bf11dd0fce11182bf21c90c7666184e7091e09c4a8c809b2e8e1e3c6618a0328260fcc3199051029213a418e91492caa3d5a274c4e909c222ea274c6531a16340c66e8ceb0db21ba2273ccc3050e123c24ac5731291123e66189632d7a11fc111893c88ff330c5798007050e1a348f48243017a0034b5e951908fe088c57885f31e26386a23fc22325bd0fce18d8a031a81026e00b809a8793005cc2943b98bb6005c41997df10450b9e0098ba68463083429393d125f507c6755861721c9076e7b6920f07a624aa0bbc1f11ece0f247be4115a2a2629a079c2b92c2d035e1108944802f2bf400b895c80b714641f9915e802f016c00b863d20ba0f74274863f12a61e84342877d2c8d005e0ed80f3070e10fc21d8299046205dc650899d30960a8424780d7002e478a06bc0d7022908c6035817681e70e1c0e684e9322603cc0bb843b19420d2c150829906924f6c4ce87a506ee0cdc21f863d0c7e13cc3428a1d1d160d6469a417782ee10ec14c86850d0e28944e880f307ba1bcc43985f282ef05dc13986870d0a03cc1ee8387087e10ec14c863d0c7e24342c6823126fa06343c190f68463071493d90f712864d2a0bbc51d01e610fc21d863d0c7e09dc279901b1bc24582079c1770c7a18fc34286870f0603cc7fd905d03b60b9a0bbc0f307ca0e1c21d82990c7e14dcb1784e726bd03ce1f2863d20ba01ac1c3843f08760a6431f86250e421db43bc82731496302411893db2c5e258439890e9075e184424a817701e61214166909b063611fc8af83590a4234e2118c3870c7e0a6421f863d0ef241743b68a4b04e601ac21d8783077211fc118915e8a5719ac85a43b98c7e0e1c31e87790eda1e0c6048273092a4df450183b8892b0a641c3863f087e18f430883b98ef218fc31e905d0eda292c173c06b087611fc1dc915e846343a43088359173e0b9c3958231220a440424a910288ff09cc34386850c7a) (q (ReplayFast.packedGroup 6 0x4dc0898c96826f04dc0ce866a826f37c41e0801b026e0f740058175006604cc07580c9234e414485881cd003e023c57582d1238a444a0cecdf1001606740ba984b01d600045018b9f163a0d0c0e7c633235106766f881750266325c8fc86fb026e03ac1e0800b2dd20f74286801b033a07342cb989d0aae5c820e6c0c9234e41448d481cf2325067601985e5309603244af83910aee13a43fd801d0cd6469c8d491930b9e3ab20bac13700661794c2581330192325c20a817503020d1404b80dd09d216041b88df10ee60f0400d8b29003a61343e184a282eb37c407581333096048c15c8175016206745009673026e137c138800107825ba41ee801b2e660c9cc4088b32c0605248188a6524a640f20ced84b057204cc07581cd033a09dc151892326cd073609980eb02ea06760588191800218cc0758001173e18c416c894b315505d613b82a327d211a209bc7cf02670ddc01840eb81d605d41bb83370266458c79e90a509d203ac0ba812322ce612c15c910d0d1e00cc2f2813722ca09c482180e502fe455cc7883910b3216149b3805282ff086c1ab4175826e459479e8133214a00d427480c901165cc44d540eb826e459409984e927d244d407590431db60a0a075cf3d214a00d48b180c92c1600bc075984b2a76022c3fa98ca81d704cc274960b22ce00bc09b913522ca09c49f48cf3054228b415f8dff221a457434780eb102664542d890de826f04cc8b193e919e63cf40058137072e57c4af783d3145a334489a4137826e002c6f88f3d214a00d48b180c901165e34c6541379896437c13b960b0a6a04dc3c081cd058e3a4c0fe80090b8a0a6a09bc13309d24fa489a81431db63792099c133026e45942e79162826f04cc151808b0ba6458a099d1631e7a032485280350266022cb9894d706aa563c09b84fd22bd04de20a8001026e4292099c19109be0a8c8b281750866455c1b58097000219d485285eb1e7a00d410d8e55019237c43b98c350782454c821817f003e1efc0998eac832305d404b8c350f9d05d62f2955c826f137c09b8635191a459209bce5504ee01e42fc85fb003617d410d803502fe1efc94b81752b86261c09b8bae82eb4a5cae195bf02ea5e9a0bfc01b01920124c268021003e13a404590431b66325a0baca1910b2243c42a8e55252e56fc36d852d0b8504de32a800b22ca04ce313837c81ff5b54b8c40cd819a0f046fe86ed1ce6386c05d951901d23c4c679805f1a7e381a066c3c115c614641e08ae331760f046fe8e1b01765e7c2c7802b129d028e0ba866a80cf2ec45eb8c23096d006e00d837700ce002c1cb40679e7a006c7be80671f02612c78d925304163cba033c01b00ce3dfcab48093b0960b1c7bd874d1e99019e00d8cf327d2019cc2582c72c1628b40f740679efa3cf400d8f8130963c6c9298f2f057e0ae4051401b80ce022c000801b01263cf4b5c8b9f00161bec7bf8f7d0bae3c6c2f5902911ca21ac34484e9033a3c34318990e8127006c033808b1e7a5ae4b49800b1efe3df478d85eb20522394435868909d2036401596190f623e044628f0c8037019c0458001019a3cf44448c4300161bec7bf8f7d0c6a3c6c2d4801b004a009c04984e911da3c32066c00104ee03fc0338f3d011602cc7a6822101263324089833c81273c6c7be85eb1e9a09c404586fb046a009401384e91e1a036406d960b05fa34c46d9918b24263b84a30406780ce022c13b80930166105432380670116024c0598415260e033497e805f0376569c24a409380ce024c7a6813314063ba2099c2210226280c3354113a3f24a1c06e409380ce088420a808b04ee191c98380cd25fa024c9dc40ff882a18d43238f7e81670b1c16282b91e7a3e047868a0b1e5d019e045800100ce03fc0058f7f022618d41388f3d026602cc4f041339efe252c16f82d90d420c1452184e9088e0954c788f248227022c07f800b00023cf4b7980b30c623dfa07fc0ff0d823cf207fc0ff1e7a07f44b140ff80023dfc31a8f3d12c602ce37d82171efa3c6c2948f0c8147093c0f740678146019c07f8f3d2c1658640598f0c81ff028c033808b059e032401080ff219600d402487bf252e52dc11485e70b56098ca6b960b0bc658649f4824f307662dcc788f47161d03fe01082cf0192023c852960b2c3240c4059c4e919e6093c0c480e90321028e04582cf01924c8c7a691a7004242c4047d7412b7d019e033808f0056028c87a809308061a0a051c1e90e19023e23190f52802084c127802f1c21019e167808b235617648d38f4d264642c45758486800309dc0478271022607c4000984b18a21bb40748e73026633cc4a596f70056586450880a321ea462c932805f0839000613b808f044202cc07f84df00ce000437680e9140239cc099854903d633cc16082b92dee017438b817f0f464c8c887400180ce09dc19981130166022c22b82a103e204dc04786fb2b0235140a48f1b1efa17ac2ff88df105e091c5af80e500020b447c08cb504fa0b1c18f9322848f0b04105c2b9060d019e05980ff09be07c413b808f2dd20f84286839300ce4964123820b196a34bc37188a5118e407a123c08f2dd207c413b833300ce496407f815d89be0d82033c0b30446044c04780e900ce33ca07fc1370f9d02ce09b87cf04ee023c6f880292dd2325c1bb81f1026e) (ReplayFast.packedGroup 6 0x2c09044e7801627b2265c00b18b512f60058fa6896f002c5b341978016065a251c00b1a59126e0058f228913002c3ab448780162762234c00b0ebd115e005903488ab002c6eb445180165152219c00b25d5109e0058aa08847002cc3c441d80165c12204c00b2675100e00592f68803002c62943fb80163d621fcc00b2b590f36005980e878f002cbbd43b780165d9a1dac00b2ed90ece0058aa6873b002ca1a409f8016027a050c00b014109e600582788433002c10c439b8016255a1cbc00b12a90e2e005894c86fb002c548437b80162a2a1b8c00b15190db60058a9286cf002c54b4361801629ea1abc00b14e10d560058a7486a7002c541433380162aa2193c00b15a90c8e0058ad2863f002c559431380162b9a183c00b153d0c160058a7685fb002c56042e980162a12169c00b158d0a8e0058ae08537002c533427f80162b7a13ec00b156909de0058ad684e3002c572425f80162aea128c00b159d093e0058a988497002c551424780162b6a114c00b151d089e0058a5e842f002c54e421380162982105c00b14dd07f60058a6c83e3002c57441ef80162ada0eec00b157107360058abc8357002c534419d80162ac20c8c00b14f105e60058a9482eb1bb465c41538ae21d420a7d7bd326d04de05381dc822718cc05d40f9878e447488c83cd1e5503ae04882190f11037677f82571f25036e05381d72b45033635b86d909c656ca03bc08100ed03262bf8d5b0a9a353a05dc09b000300a403c80db019200045a58d092b02082419c86bf19da1ca405d8d4319461584a2140bb819a00045a5854b017500060c0800081930324000cd0900522d2c2b280790f2600041ce8ac8819301e405d8d09041203742b8856d0191037606686d50175036e03c80cd017600a463c833f1a1225ac27f8d568177036c0148d6109ee02ea06dcd61005213dc06e8b4b01b6342206ec0290aae13dc684958105d64d3c63c83230d7e33b206dd36b00f103362738d65005259ac35b915f0a2a34241048e6d019a1b6c1918335198233b4b428c78819b00a435b82bb2a323302064cd4312f6357205dd7971a1102d67d58fe302923bf2058c5652d1d028e080813f04bd025e2838b3c812b0a1c4a4408f976e2e3ca759668811b132c2f84089878632bc1708c62804b40cc12b8f98803704b436f841b0d260b4a005c00b04ee191c07581370112006c012800b011a517443685b926026434228408d8036582c046918b124202249f48cf300160b1451683150145023600d89210112002c09b80eb188633245cf82c526023a247e44025805e33cc1fd82d8803704dc045808909d2009407580c9011a006c0a4907b2062023c1748354811b002c09b8277019a191c075809701610226005813701d602240468e072b4e017c05a8c470176025400d80cd01b346346fe40958116052483980948177002c64640b58112023461a40a38cd6025c8d4408d8056002c09b808b01d60324046827f1262025c05881751efd025e07580010c660db2044c0db0056002c09b808b01d6290c6e28a4502e250544ba972104fe02c42118ee92259002e09b800b01d6022c20a80890036052404a80972c164c6406494d7026e10540d5912c812f025c22681b90a61025e16280970e19002e2ef800b2bda022420a8137011603ac00d81490129002e13b800b1b72177c3218615319e18940448415026e03ac0008271003615ec612912d03fa053c0a8979319a232fc04b851b01b9025683d89ff206102260758137011602540448415078237f40518ae3294602ec06c820b264609c411180b502f22e2a06cd0f51bd64c8a05ac3c11bfa028c05a84150446082cbb9819d0b9502261e0813701d6022c6fe809501462b8c20a83b70776132c2638005001a003c04480d903e202d499190f5044609c42e5873302a65c0a06cc3c1026e37f457194a31486036c26384cb011603ac2dc822701b202d40be820b2646153cc7d8c350a3a15dcb9040b5869202d206cc5b912c21cdc55f4089878204dc6fe80950776003400280a327d202242dc8dc7044e036430997e481b350ec20480b58cd64c8a044c13707822b8c6fe8095076e131c13b83bb2e52028ca5194a7026e022c27480252f3e0f046fe8e1b15c6137c20a80eb000211542268327056a1e6c4608d45118e052414188251eee0224bc8849b04e2517a051c213012e373c9f48a22812b04dc13b85bf2fbe028c04a8097016a037204ac0eb026e0f0407c8d45029237f40518e1b04e209dcbef85c10b7e105406c800700120254110824b2fca0a6c0f740d9826e35142db808b01d6089c06c82b90399036607581371a8a05241e08dfd1c36022c13b97df08aa16fc571932303de19ac06c80db097a2924a858e8100a60ed419d91cc81f309c409b808b04ee5f7c22a85bf0b6e57b4b05802f28ba533c9918113032219ac8c58ec2814709c413b97df026e37f42f385c10b6e02ec6e798cf19060eccc78840101f257b4017945d023a028c99140f9826e022c22a96830c1a087422b841506ce03ac6a28149004e022406d8095086e0064244972101f23ddc2568e4126c22d7a044c0c909d207bcc76808883e314c41a582b903e1073616381cd16bd082e15c853103e30b1c0f4cb5f1a8a07365058cb0833b0ffcc674175ac16491c9778355219904de019984b02ea))))) (q (q (q (ReplayFast.packedGroup 6 0x16c1c184c3082a45849208f7b13fe432208ec4c3001212ec060811d00b6014c187818b002e143411d815700f2137c312808b02ee10d42308409031a57bc29b418d8986002425d80c1023a016c029830f0316005c286823b02ae41ba0bbd1612bde5c820abc377087e10ec1ee8f7b2482491419b8585026b4bd4900411d9be2030426f805b0012014c0c593310f16546408e8dfd098e04d45f48bbb2082577209ac0c10316016c029801700f2137c09a82390a8e3cea09ac45728322ed40868082823b5ae413340c18012030409a81eb00b6145c26180172fbe177cb2586430c2a088408e818d088211e436940c182ae016c26180c102ee37fc1c383e682ef055c06080093222005c62b95ef047503060ab801700120304c888c5702ee0eb49a9805b0a2e3dcc321861504fe08840148dd105b909fe0ab80171ee6190c30a80093222315c0bb83ad26a6016c28b82211ba215dc397827e818305dc00b81571b72016c28b8009099e3dcc52687a70ac60c8406083b88643005c0ab8f732c96016c35181ed8cd6060a0bbc3e502af002409d980709b61dbc3bf8c6d00b605da09dc0171b725f7c8fd85df04f2236429440c1ac3a0d2202dc517002e016c1a281710bbe47ba02dc01704f2130c02d8441002e36e428b80c11a4a47ec2f340c18986016c21a92bb0ade10ec0dc831b002e098c28b8009097618948fd85df04420ae416396e10c863ca406097fd1bfa022c28d81570f8204ea060c3e1098e0f9a02dc0171b72145c00484c30182016c2ef96e10a5214fc11081e712a219940b6843f300a0ae41f3856320de3ca2064c0172bde175a02dc4c300b6030600b964b0bba202202dc0170f8e060428b84c304de07b40f380c1017a2544441893f087e026415c868d002e5f7c8a4826f2e5207cc00495191e5211f42ef808b0012130c20a805b300e062c0f480c90395016e00b8db90d8e127c1ac805a862f5a0c86f90ff0b5e43ea004c0090a2d05de00b8fa102ee1c6c2e38bce85cf117429c427f8e3614747878b6504fe2fb473e8d988013005c13c80090986005c18b91fb0bbe164c6dc97df2dc2190ca6885290442185414a8df10bfe200c4a8832105cd0c5e2d880170bb236e43ad97df078200248fd85df04420c5c14a852915e203042ff95ef24d62544190851d0a5517fe00b85df23f636e429480090902130c794987b127e15dc28e866b1ea644ec2edc14920a1176600b8db9001216c4240875b0bb6592c16582c104423ca22d8c0170f4e36e4bef91fb0f8a14fc14386f88a7f005c2ef8221100614a214ac0172fbe47ec2ef8221051a190c14a98ac8353354c0d484248657005c6dc94c90656190a004c009002e36e4171861306571854b3042e3802e529a11ac6151cbe60920bdc01723f6177c3ba8e5f0c850026261856f0876005c6dc97df02f6002400785b1090a47ec60493ab0fc208d41a485d8846b005c6dc84c308761054c8c818b07ce0cac896417d811619f46ee8651046905ee0bd84c3002e36e499f97df086a177c41f417b82fa130c21d81eb03da05ec0a980172fbe177c75982e32b6905f6261856f002e36e40be933f086a144c0c5918b0a7e07b40bd96550bcf177c29445b18986005cbef8435001e00242ef8dd08a7701f4274417d8e7205f499f85e70a75145e00282ad8c0e03142ef82e2811b1b249a08bac800f321c72d8c84800b001c156808d181200142ef984b02a6005cb7097df299218048e99519146e0f8428a408d800e177c60482ad000a612c0a980172dc253243e28601011a546451b83e10a2d0ab600b876f0ee247ec300905904f1049600b91fa800f18346f895f1055a054c0928c09000a2abc6fe818b000d049636595f10116001c2ff81e8800f553c27482ad0c1a302400385b1024a130c2b897fa8b631d44a2d85b0855b28d426184150c1a612caf8808b03d21844a2d9167221a0ab482141e983d25cc2308c15309be005c312800106e231dc6548c708c1b612c0a9801707c23024002808d0f8a5f7c30791d30f4d054e0a98607802e09e20a9c5df309630240028153018a0b8a0a9c4c3050228d438d860705f2258c8af8a350e36016c6ac81531ce9181e00b97df0775180600b8db9112d17fe20a84c28be3005c6dc42e998522dbc1748e7d160d179e26184352b151786a02980c8bb312149a082cc8baf19942944425945218a4813440986c22fa46548bdc8317005c0c543c583ba0b9412542e3802e190cb70944485c3102417582e1042d02de18d871b0a1a1e8c26f978d016e000c66382398a0e594411c85be84671a648c5418f8d324bca0acc5370115055e90284b120cd04ee86784b12061012683d8233208500d64208e250fd204b41048799122e1b6c1a8815702b20b8c95487090276039401a801f0bd6174434780490f7e20bc0c788d5320e1cb4212400b80160f12075c00b01d51736005870e85cf002c173412b801604aa2e3c00b11e104a600581288b87002c35245878016161a001c00b000516fe0059090828f002c0a345b380162a922d8c00b13e906a600581a88b57002c35a45a9801620a22d3c00b1b6d166600587fe8b1f002c39a458d80162c922c4c00b1bc115fe00588a28ad3002c4da454f8016298a0d3c00b034d151e0058b2c8a6b002c30c45298016186a28dc00b1a01141e0058dc28243) (q (ReplayFast.packedGroup 6 0x384061923b0a12142c06d8cfc81c30024078856503fe09cc00d8cab033a04b408697091a321bac1a78cfd008e019c97d87e71a1a1fcc33791cf25d2337a06dca271a310156139801b033a015406181ff28ea343405780db01a5029ec6d8bb080ab0fa495d819d0012081c1398a5b042a060400d8d171a1a02bc97d865301a61bc4022804100a233f4284923b0b4a344c2a087270dee067410380f119560d444fb89f91a323324bca86db09fa590407089070956095cb00401b8fb223f46558d1701e204b400d805507d24aec68686531bba2ec202ac7270a9a06741038a5b1a2e1f4c48287d1116e222c3ea87e900124f042928d0d071233f45d88067230612743a7401b8012074c10a8d170fa2222c655819d1a2605cc2b6801b03f601541f493c11a1a0e2467e8a27101e346202ac56d13de53b4264876d2475006e6558009025a06741038a5b1a2e1f6447e87d111161f54420835113ee27e405381f3018a10c468693c10ca6376ca7b80550d020e4c313862f0f721e1c664801a83a703c406181ff1a2e1f543f48cab00120674096810d00ce33f41c48d0d015e194c0add4951761019e27d98a08013026c68a82491a2a345c3cd819d041e166c46688d30fae056c68c806703a603540048bb082b70c3c0ce8d1502b60c046888d170f36083c2cd88cb1152596c37d827907820004cb288070a264352180c279182e056c68b8d15033a083c5d8918332ca0c02187d1831761002637d9183033a345c68a820f203e5e4c466865111f20024c624301b0163432179cbb1033a0b5e06180a10a75056e0ce8cfd008e026c0008bb123063dfa06dc07d1761019e0338d11033a34541078d1702b6594446688f9119622a43ed8279182e0bcc33782d719fa1bc406d8bb10ece3772179c6fb033a34541078d172ca2231c445879b1a1a194cb1d8ddb0732580c004c73f00110b5e1e080671a2204bc37d819d1a2a083c68b815b2ca2232c45489f713f20b5c1c984c50ece1b7437096032f26173c5d8862b2ae50b5e13c94d1182d019e68a819d041e0b5c0578d0d00ce0e942868c9707c5019ebe98d17033a000467e804700ce18cc7bf42d7894a5f4c655427984c609e20adc2491a2905060ad8b1102820dec04d8c6b015e194ca4a8b7a83b310f4274415b98c60dec1038141089e001404d8c6b0ca602bc0ad878f16f615543198c5f0a961b2cb4d924a82b70dec103809b18d605043298c690aae38545bd414198c20c3c0a0815b0712143c56c8c6518c637a408f830082b70c4425e8c690282026c635866f02b621d49ef94d118ca319c1c9812f09d6594446588a9098211b4631415b98be0dec5bd8081013631ac31a84bd18d2265c2ad815b11924f4c40e831b08c6379c12e414198ba145c04d8c6b03b217dc0a087a305ae318c28b8c5d013631ac10a93ef18be056c31883790ac215b40b9942d23e10b5e04d8c6b16f60d2c87a81ce82831bec631837b18ba31a4280809b008e31ac2f080ad0f1e57d44658841015202ac0418eb1004624940a08207137e27042ab810704561edc41b884705e62dec3198e1520a6114c3b38ed905ad076662e809b18d61e3c0ec887b11f254945ff837b008e53441c98c6309f60f620ecc37b18ba011c04d8c6b0f1e233445588bd2bea31a40ec8c5f02b6026c635837b0c621e8c461867d162223dc91d887918c6137c1ed41d98f46377c9f78c670ffa2c44631846b03b220b4632430f813631ac1bd842b061e0c6462e85fb1886081c02385052a322dec632812f070653f41ef87eb12260554348849d18c50f7e04d92ed18d50e0e04d8c6b25da22aa190c5052cb621dc1ec4319861e026c6308c4304f20a4e32c866f018a09bc95d988b079a07240349401003208942e5829321c90c4604d8278861f318c36585ee85fb17ec3ca850505fa23fc48b98232f410bf63ed87ef0de2075ca5a415b82b6317c6358b7b05fa41545ff42fd86f6020410388fa82b7317c1bd8c6b18ce31840ad888b11e61f92174d4190abe09f203cc09b00f10b76bc8800285a7026c59f42ab808a20620abc77902ad0516339814485130bc430f427fb1260c4211dc3190141005e00b823a84cf161c0004247802e592a11cc0172fbd08d64cf80008403267400041d58a0e21fa0bdc5bb116905de6e9835482af1874208404d8046013209ac28921c904763c681d481ef011c07b40c1a5be497a037d8b701160f4c97e406b87be272202dc06b0001002664b808a80030004060800900b6130c03785770316005c286817b047501be0378001018200240c580170a1a5f7c02d811d0a3a177c23f906f0b9a3da208ec0170a1a05dc11d406f80020304004818b002e143411d805b0976130c21d83dd00de14749208f7b22c204d4922406f802e1774321843b046900066f880c1023a062c26f805b0012130c00b8625000237f41c984c7031a00a43c7815716c20a6ca2780a500de2d749ef85770a3a5c920abc017018204740c58001001237f4263818d0052055c4d78246831b022c6588c2f09320aaa0abc08b018200240008dfd098e04740c580172fbe016c312807d040213a42e68451186a0eec29b92bb00521e3ca2b806e8003016c1c180170002047406084df098618940ab8435088213a40c696490caa194c17492bb05fa157c5a2418d969201f416941578116) (ReplayFast.packedGroup 6 0x86010804900aa099a024cdf1004204ec18885171bfa130c14a8415174644b2010c02100aa0ab400282a1004208d4100831b0c4a01241bb95650bba283c14c833709d217c4030832b09023a2c43e8d35060e122403e94108093008410083e1024a012202bc4512ea21662024c5df062217c411c931106410086024818b0a2e130c20a8049024a0c44131831b000218946f8808b00ae02ec0598021012653441a7812300c61bec067854b063205f41a8856511fa052406187f709460662091d90922a61ef485240938002164c25d84c7144215ecaf7847680af00046fe97310b26131c510818d1c15012602b87e30002130cbf481530e365f5c0f183b8805b325c0169565034e202c09181a7087a024c024874d20a2052489a4049a0f205248b0402d834e00b483f8f810292459a016cc97087a00b4ab281a730961794150840d30f637c43b983c1084210bc0248411248d012634785d1086212bc0249043303640c2218d16124a64322217d125095e40f2210c80b082210bc210903c885f38ec34788e10e8e1c048b04421a21a052479744118e8e4902206cc97087a5594290405780b6015a204c63300510f96131831087bf01c4054846682bf08241b188590fd226040af43db85e213c4097846529fa58240b540b782220bac272840c8137026c05b42dd81360b72149c09b05250f6604d993884cf026c1334029813600a2001c09b00050f5e04d8742879b026c2d943cb813620321e4c09b12590eee04d967a876f026c6ba41d5813607521ccc09b1101016604d805881eb026c07a43838136163a1bdc09b0e050de604d863886e7026c2394177813605da1b5c09b0b790d4604d854e869f026c29a4321813614a218cc09b0a350c3e04d91b4861b026c7a44307813612da180c09b23050bf604d955a85e7026c62842e381360f3216dc09b19ad0b5e04d83b685ab026cb8342c98136336a141c09b263909e604d87a684eb026c58c42738136301a138c09b1915097e04d8d1e849f026c6c3424981362da2123c09b04e107fe04d825e83e3026c12741e7813632620e9c09b1a7506a604d8c9e833b026c69b41738136339a0b4c09b1a65059e04d81f082c7026c591415b813634ba0abc09b1901050e04d8d72823b026c64d41038a5a2152071c93105b1032600f87ad02060322007c00f14a90386884825524c502ae05580d481b70d2c87a8f4c8193007448140c385ca0c1c2708cba80c3091c26185f10002032484140579be2015c030861505c502e6b94826e80c3145c26185f100021114bf4856b15c61c6c03181a9094e4d2c24640578e36145c2618239000201b421c84410b46168470e81e303ce1db43b884510a7a20441dd8ae31cea018c6af867122bd01560c5805a8037006c89a8257003a173c01990a51caa086c2f59763253a10542178df122ae0f041b580510c1604cc821814327761f2c21088e30b6a19d40a583730c05006e00d91352c16410c0e2828280371894493400985e6002402b8273182e0f24686865d00aa346400d8d111c4603c408e8d1280af015468c878d003634440ce8d1700ae030c0308cfd0b5613b42fd804705fa34342b4832113c20e4c35f8fbe80c301840ce800900ae030c10380550036593c68b8d190f1a344436c80f12d8205040568d130172036cc5281a71ca1036e18d83451762337c8c187290942576a05ccd1700aa346400d8d110ca619546868c1729a20e4c3c28293199102b63c686d90d2a047413a982f114a19d48a140a78ada2662030c0552f29015e02a84c301e25e540868181033a2ec40509183068601f47fb902f05923eba02ac05519fa2ec4004850f033a648416b4055833a006c688800904ca34341e48d1700ae015460b405780ae32ac0ce8009003634441328d0d0792296c68b84ef008e2ec426186331f160674261801b1a220994686866f008e081c00487a301e201841ba8c970cde0f2c37383c11ee23044c2f8f9680c345243378721014e0e4c95c806102ad029e277812f0dc6229c45588af120a21ec3f783d702aa12b4258874e80af00240ce801b1a22099468683c90f461bb402b8c170cde0b6c8a48a37061a0f3202bc19d0012006c68882651a1a0f2468b8055815a1bc43ec88fd202a2ec200dd519001232ac00d8c1700aa085402b8cfd07125a1c6868d1714b6029c664812d0cba067468c86db05aa081c056835101e25e54b2084fd257e038c0838373122a242c48987d91126106c47c80d32a421c640bf94f6814f002402b86f719f9015e0048055017206740238207195634643c685052f2a038a02ac0550136345a02ac0c30036305c32a819d015a056a00dccab001206741398d1700aa1e8c68c801b144e33f200dccab001201543d18d190f1609cc00d8d1704c612ec0ce83c107123434057865300ae344c0789795014e056c06140a79956346436d83510012067410a856d1992081c27e964101c64a6406980a31229015e32986db06a20674393805708ea22444208ddb0f8253e202ac00904e6006c68b8cab13ee27e40ce805501b6344c05383891a1a02bc9e08653112a222c47980e1040e12946ee92fb01a605a40b3801d00825802070c19d015e07fc0b184a4814f036c07080c304e6344c68b80a703390386004827319fa345c655819d144e02e468c40db801209cc68b8cab033a))) (q (ReplayFast.packedGroup 6 0x8485580f522f504760108f15212a40cc07ac31104c617ac2bc40e18572001205fc11300423dfc92390cd22ca02fcadf82cf05a244a449093e4817f00847bf90cd252e237c7f3924b2c164f9205dc0211efe022c92390cd13fe4592058c0e1205902be1d989b7137a0bf2053c2cd0009029612b9050802b017c00a40a385663c2204fc4cb099208ea03fc78f0c660292013c08b225a202c1299037004e0c5a03dd50b02250186365822c80a3280c5cf40158056027a002c141000a005401080a3000a047a00ac005025a09d419d805110ba00543fb815700fe02c40144051800a09d419d87932fde04b200ac01500c2001413a8051023a15acc0080f50855014642e87f70676154c1dd8194808b1b6427196ce800b018400a800515b262fc3c9842b0d960e242278181078204b41cc80070bde323a003c20d06c6216448788a90fd213c4097941b302e119414494fd02d600dc02285f5073e1f7c96a4005800a04b4106807b04e2001c63d89b11909001e03d806100a210ac00a97e90a12001a03dc05108561e4c0028181002a0f04096820d069a02bc05384e12fc25fbc319863110ba215442d87d9112623e497d93eb1bb601ec00e80372ad617a43e487ab07421b642968464814f0144215800500c20054096820d061a029c0ab97e90a1200a406681e6814f00143c9812d015e50f403c405180c22b6400a4005800a0ce45c04005800a018400a812d0672014403c8b7f0a5e197c2158d7f24ed0146030854b0ae21b2c1c24015802a10ac02880610a96018428b80bb002a10ac0288a6b014743d41a591a920a218cc98b40518a2e014487a834b06d616a40508ff680a3014409680a301e2011c5c185270102639a051c31100c2005421580510f4604b405d820d014626c418d833908c6064c2fe92772a321bb45c280a7140209945c0866f09b1028e030836b00a20054215812d017608345bf84fb0672149cbdd85fd10ae1d944368905017e033a028c12d017608340288c6f18e65f9c4d8405180a231c4030801508561e8c6ef93ef18ea2c4c38f8c7280a302ec096805107da2df2028c9c3138a005405d812d00a2149c5be4051815e194c3ce820d069a217442a885b0fb2224c47c92fb08b653dc02085e90c5e189cab986030e46237c20d87ab0dba0e8200ac12d014605f463880af0176194c4e189c50df61e74106834d12c6147c291801508de4ed4311885910ba215402280410bf217d431388a911264fac02883db2a8a21c41b289a111ad028e05d879d025a062cbf7885910b6243c47c80a30bf65e841f6876717061becb4d84f90e0d028e051971118e5028e051818b06f61bec4b18517068e44fa051c0611626085437d89631386271405d879d025a062cbf78857120a207442e820d069a0bd40c88c01018a28cc5be837b024e0fb41ef97bb281a269c2fc85f50c9e1ab437f8541100a057c0b580a3027506463ce97ef10b623e442a882510ba1f64a9a89ad117e3a6c155932483170ce45be817d872a04b20bcd0a92b6503d6b888028817704b405d804702f20bcc07a8273117e1f5c42d852700f105e605d802909f604b4023879302bd04b60968179045104b60be80610a9604b20bec4690802047c949417983e20df40a0820913620ce41ab412d80c204b42a081791c3a04b40be822682f310ac0f8817906e217ec26f8715028105e626f812d08560184284837d0d960db4b4d854d0ac21b640bc82291bbe00147ae8141076a080a0bec56506f904b60f8814106ae18cc19c8209134d0186030812d170501860968357032201840be831b1cee05020bec14100c206440be812d06ae4e1c469885f0316014c73b851f2d2610ac23192770dda11ec092812d1ce60a44030819102fa0d5c9c388c9110e083c0c58053000201b42c586bb10ce0dac5bf8149085a114c24c90848323155c030418b80c208140be85592642234c42f8e53028105f603c812d80c204b40a081559dca00a209dc81b047a0972096c633025a00048d48339028104b618d8061028252fc42e88cf025a27944308060825b04ec18d8141025a01840a9d4bf10ba233c5d48028825b0c6c0308141297e215c482885d119e0844b2884df025904ee18d806102820d1c09d82e11cee155c1e1413b86360504a5f885d119e084418880f50dda2804b28830309be647c82c412581d228044ef97c280c3054c1e0814103520d9c5c3831104c6018462789f30a3e2164420812509be04ec215838d29f213c40aa87c108dd0556c058c8882770d9c0d4851f10ae2414096c71b0d565032092c3670352050403089f30a3e215c482885910822e1c3ce83df189e04b4188826302a604ec0208045040e272c0fa81250856000c3198339134e12bca064125a9f2389438a85eb2f8d01865c38153028206a43ce8367040e0004c2581250c660ce44d3946b299a15040308c7e824b0c441b380af0249054e0a081a90f3a0d9c1038c77072a011c2158b8727ea18cc19c8df5162e269cbdd885910ba15043b287e90fb2150c06a80d10d56075c036871b09be17f40aa89f302021bb470c82de827705041b3813b0fae216c2938b868277050479e89f306ce081c45f92fb180a04961498c8882471d4c50040c38e4e1daa059c19117822f6c1ca800881270a245f2406180da1132024c2b904460a1c24a840721c9) (q (ReplayFast.packedGroup 6 0x4cb42e0805d005647140db89bb05dd057e00a815700ba00ac0af819083331434a8c80ae832300b426f805900420f8422183f907f6121c05c88030cda183ca8c81d482bf005402e802d00560164010850907c2110c05c4129915a02262ed8f4c802b055c02e802d0056016402f8129002a10540af80890df602ec707806282bf105428793ef0ede253c03180ba811301740168015082a00ac05d805907c2017c0948089324624c42a481a302be44b2044c05d005a005420a80bb00b2055c031850d0112088c204805900ba00b4015850d0322005421b81290302017c0d383c10332124c4b983f1238a3ca20ccc48501161c4c34d83250e2224f4299408b811619fc0e54089834e0014b0c808928b6064e2428158832301740168015005610dc02c83e10252055c0d3845d08be0ea41d283ff229236bcc45928907d647a4a0081672c320fdc745808882cf0d145b5415780ba098c01680bf817e3cf2076c0590a12015c2b880b8817f00840459165214a0dfc8b140bd805a0f8205cc3f907f6121cba8868c8147016479e83c104c600848a790ab22f6174c7698380813f64cc8af409b80c64232037c2b9022501760d387ce80b301ec02c805d00de60147d0406f80b202e40378f3d22be0f441ea8df1229901be02e809b0572612c079806e8137017402c807b0df602e4010809b04460b1c0898063018d026e03d86fb000a612c17c84d32505017605c805900ba2b8a031c63305f9017605c805900ba29746f8816680bb016405c805d1e7a457c1ea916280bb016403d91b10042031c12b8425034e00ac05c88ad000a088c3a4838f11b90166031809b00b206ec0d780a30572088c089802b073a0b1c476802d00f61bec05c805d013e037c05e826909aa145205ec09b2292164c8e484c709cd027e0108f7103b61d1c47a405d805602f4048805d12de0c8404f97f680b3026c01580a30172107421180a10b324524121805901d9028e04d802d00f61bec05c800500c623b4c0280a302ae4a0cb98409b817e02e403d809b0bf637c437d83c92e6102fe05c807b013637c403182c719621c04b98409b9be2018c04d8005058a0b1c05c82b9004262dc0c9409b9be202fc1348063017201ec37d82a11bfa026c1a58347042a46cc5194113850e125412190e4817f37c4037c06f0171018e05c80631be2542c05c80631be201ec05f85fb229202e403d86fb0042550c7b88e1b05f902fe6f880630172542c0109246817301ec37d831d022600848b2406380f61bec28c807b0df6008405f819100c6044c89f80b919a252ec0d381c10805064603d8191234e3d342fd804703fe0bc489a419180f61bec09b819129060656196872a832301ec37d80bf026e050410a822104d208fc519864b0a2905063358a03067904de6f89730817f01ec002984b017e04dc19f91a6826f001437d85fb07923cf402383d303fe0cc489840bf80f61bec010857b2fce044c89f40b984d201ec37d8d4119a252ec11f8da3042a482c5a38514813755b403d407f87fa09044a9407b9be201ec188807f017200acc0296730b3206bc0dd8545017e02e40d3807b300a01fc38d8311005659cc2cc81bb028206bc4b7854909be0e7403693310a2200a4001878f0c96026c0fd8137084d050632697b5092502e605f8ae3017e37f405c814081f318cc12340e584265e440fe40b9862203e413580b900f601fc05f802105c63514b9882f506060c240c88b5f06ea039498c8cb1320e20bc4808eb90916022a0a0c0f9017201ec05f8021244e386c0a08191000a0b1c0c9c1e9011503e603780be817301ec188807f017e0084af6960b0b6e59cc07c80b91de903e6af685b9058a0014b05973b26e628041a5877b033e4634b4a88f5054e03e20c8cd4516be0a94b98406f80425a0c03780bb04aa13a2051c0a32d29062e0108fc880f702fc03d8df1264600840c8818b248d037601080dc83234c8c25c817d0317095c274417d80423dfa00cc311051a0c2c1458ac516d609a40fd8019007a0dba0b3c021081e461c12b83cf23d501ee03f80bf005601ec38d961907562b8a03dc31100fe02fc0168dfd00f6164c20e84030a96144203dc0bf005a37f49918311004213340b3807b083a09a40db8b390709059e0108f7f0972491a053c2a9014d02e68a480b881db1de43bf82c70572088c2e58df10d520d7c6fe407f817e03b403f80470672073203fc02100fe03b40e7838281db01fc7a6876100fe0c440b38f4d03a2057c076802102e20cfc0028e8716d6351c7c5415f867218cc0e940ed80fe3d340e8831102ce4524062821502be0f5ca6892bb0ae20b8c034920b02e228cc04c81c10c9603b4498813c82bf3cf403f8f4d03a20c440b380bf00423c740af817d2c16492c1588005057e3cd46f882d128ce0ce42698cb682fb3944841905482bf0c448a48403034e07040b882e280ff01fc0af816780423dfc0be863302ce08c40e9417d8c66093a0afc0bf06360e0c03f8047039a0c9c1048653053901fe18894d100fe3cf41c180bf004218cc6f8954282830ae4181829680ff0c4403f95190b2603cc269407f87260c6c05f8c43028216341a282e300fd05061d98141008e03420abc02b2a32164c02e855101c505061d982fd06221f443e9888b103a376c12c84dd136d01fe1c98e1b05fa0ecc03f89b6825b) (ReplayFast.packedGroup 6 0x491c1888059078200842e880f505ed01ce01080b12256492c2e7981b00e502eeb5d875a8093088c00480b70622016426f80210892021402495ed299e02fc4a881c904fe47a47e3832104de5aec05c404984460c440e2866500920d148f4832104de5aec02b80b98a0e34e403189b732ca0bf205bc31100b2008410a8571089a0f741c3984b1fe2058416281be80130c4402c83c1004202e405d80b7042a142464b80bd001203c410483391bea216441e80cb04461fc44c99319019a33241788c0f017e0edc08e40cd8042226c08c40cb81e20014c5f983902220ada05ecc97079502de05b80bb81720c4402c84df0a1e325c1e584e90176095c1bc40b98622016426f8541192e02e437d850f0a0e00d405e80c901020024065934f134e050a065c33900110326188805907820084780902b1f86401c2e980f4817b0c041418ee5061d02e664b85410622016426f8021016e14242b6905507c2102c980800901e2082419c80bb076e0bc435b8178816f02dc01b8282816f325c1888263004200dc28995191a725fca057c0af1faa095c89740b58042484412b900a815f02bc12b81d91bda3f040b29004815f008492a89fb21ad01d60108074812f008404b9253201a095c90a40978042430412b8fba8113448412b8fd080fb09848bf4075a05a095c931404d805e28ba01bc03509be00dc03a804d111901d618880591fb600dc01a84df009a6034466807511f2232c487831100b2348403e8ddc810b53441ee844c80fb1d9c289980b257e346a03ac4df006e141c3199964809b00dc188805909be144ca8c804d301626da026c50700c66592020d2df0be500de01b81d30082383c16a4041806e074c3cb80350a0e0c4402c84df0a2600a4c05825f2a02232446689050fae13d471385570d6e655480740378a26137cbcb9519059100d601a81ff02aa091a01ac5070622016426f803703ba1e7401a850d00060a8c05b800501f20ce46fa80150442215ca66881d0036096c11791490646194c4c5867b04a201041e28e4900920492020c12f062201641e08263004232540fa9479215500d601b81dd072e0e6c18880590782137c18982f11432216442f88410a265464125803529f100de0ae827d006e26bc10985070a2601040028633067e4c32020c31100b2137c2ab863332ca414c18f83330cde05c40b383a706dd00de18880590a1a073413e95190896085a00dc04d0082021403a807d062201640378f3d0782137c0a382230442022400d857f00520e2c28785090b4e09dc097828902d600dc064401b80da008408690432c1657b46ff913f234e006c89b4089809a010403e806f0622016426f827d012e0772026c04100fa01bc26f804d03fe09f40869218809b164403e84710b7d0106020859109be0394020859100de137cbcb8088808301bc1e38021015e013402091650c660b4a026c027062101061ad885d069a0c4402c8f3d0082032c1e0826300421794c2583dd054244d4af69043027e42948b1915322ca078410d87c10b9e0da40268e5b01e902be037831100b2137c0fe829b012f143c2848096811301f416980891679025e1e380970426082c06681aa812f0f1c08695dd039a07bc16b967c80df0c4400cc01504c6008400c984b01b60d2c33091a700de3fdc7db837f1fd501be0378019069619848d380db3096098c3198021216d01be00c834b0cc2469c06d8005002a0bac0ff806f00fa0b4a037c0590782098c0108ff71f6e18dca6a401980ba025c00c806f015e02d40ce855f03fd02d67a691a7002a01641e0826305e2181446f92972b863edc03e8153048d02be03782d302a60922037c34306720b4a00cc09700de2c9c02e85970442088cb99802b002a08640a080191376624c13485770a3a36d405a80a704ae1aac229406f812e02f403780bf20a101be04b8f4d234e088402e801500b20f04010821900de02f437d90512c1636d413486450ba203d49ba40978446017402c83c106360b1c15c95ed0226025c53280af0df61c6c26f80b901da03ac00182e9167503b637d82dd01d718cc35e811c817300a41e680b929a60b6a05cc19d05a615f45d440af84460ae4089805d00dd025e11182b902260b1c18d805d00de1c6c26f8097005204340b182e505a5025e03780af012e043400140af8112109ca69810d04250226bc894a11cfa2cea037cb1d07660bf473e8d3880bb017405780b900de02bc05c80bf00b235fc0a08088817f0a1c1f98243091d02f60a48f4c817301640578d7f00ba00141a5945d021204a2057c059015e612c0fc8c42815f005402c83c1004202bc16382b915fe162417e863320d502be110801500b202bc57f850f046e4714497866b23c23d32057c0210b120bf40a086331fed017602c85e3044a088c57f8005069604a4621811b209a038a015c05d04d619a433780af127a02e409a96bb005502e602e80db06961984a2e85da815f017413580150042178c1128223000a0d2c0948645110a0e8a02ec26b002a015e010947680570f1c2c480ae804f098c05f40158056009c050842300b2017400a802d00420f8422180ed00ae48b40754027802a4aec02c805d02be02f40d881a501be00ac07681bb02ae00b40d3806d0042141c0cc80b9077e5d4420a80910ade16dc2e08481265a0a840c88a5704d2056401341918b6e)))) (q (q (ReplayFast.packedGroup 6 0x2fb45f28bb52a2e0a22011c2b90695008600180588033043400c401f8d6e02b200dc0a92c010066103818700cd004e0fa93811775003603c8b9f2e46126c149980d2cee1ed2001c31100420054001801909d2006c12b916480133f947da8fe90ba203d2001c0130622005426f8009016e00348218027003e008c2a08ed1005600143658111000500ae00f8311002a002401580230ea615bc05b83d90bc60034009802104420b1cbe18fc704d6292c3be837500d664941b783af158a3f82015c01f0bc60c4400a80092ac61a6c28686cf090215bc024401f8026003418880150012008400f8075062215bc35380a70366015c134826b01f6284a00fc023001a3cf40099043003e0c440158f310812028a015c013001a410c79e8311002a098c01083dd0bca00cc1c8984b15ee0ae401c4027802600348218311002a002405b8023004e0884111802b04f21c7402b826904d604e498f8a4b12b2059c01a8ff5006e349a01cc01f214a458c2748fdd22ae2ca42f5826c806b352c2648503014d00ae18880270a1a005400480230ade150405b80350a0e137c015831b068a01f401c402b805600340108af680570c4401380bb0a1a088c11080150012008c2b780130ea60b1c361832506ea3ca4be19925031e08fc01f4027b0960c44006802680470c4400a8009004201d2006c311002a002405b80350026008426f800d00923864042844900e6008c1f480e90852025c4f9400d8622005400480b7006a004c2a0800d000a022409485e331c26324060802a81130c4400a8009016e00d4015807daa32134428980f30ea61bb4b399058805700144f993a105e500361888015001215bc2a080b7006a141c26f82210446003418d834530f65fd426880230a1a00ac01ccee327a605a4014815b1b9a05ca015c507269e077c06182da801b0c4400a800900260084be18ce100561d4c01c97f5004659cc074826f001a47a41ee84468073088c1108171140a5b4c0b3828d0516214411f8939075e3aca015c0130622005467097c304460884004856f016e029c1ec802b03c600e4447892f137608fc0b38779053e1e0c01fcfe1075e0dba01cc311002a5fd401180bb06ea1b0cc92826e8057004c188801519c25f0c1108009004206f4a72895b02de5fd401f802307ba02ecbf2837480270c4400a960b005e00ac00480b70072004c0d081ad037201f44ef84d1004614348c583150112045c4a8800d027a2ab2044c021000a28bc2c083a30c89004e01c808900260c4400a802b001202dc01a802f0042137c02480850892008c1f4979102ea025e33384b505e5022618880150056002405b802f13be134401c89f300920b1408b895117262ab48c6800c8073004c188801500560024010803900eb0124c25844c807306e489a4013862200540158009016e00bcb0583c1063601cc0d689df09a201f4009807504d22ab451783ef231a003479e803901120ce40ce40898672349c35b86bd0c6604b203ec0c50cde0fbc29c4075805601cc2a084df0622005400480b713be13440d6831b005e04040098269155a28bc1f78127231a58c4006c311002a002405b803509be008c37d800c80270c4400a831b03150036009800c80e70c4400a8049067e0012015c02f06220054015811b0a6201f400c866b158a01d4039989306220084c34835d153602146be4075862214c400a802100323f1c134811b00fa19acc49802f1b6a167c03a407d80360c4400a80191fb101ce010807280eb00842bb851d00e73f8c8bb8257003501c640585cf0489012e24984f28073008403e402589060562011c009016e137c70780b8802702a403885070a82034c02587d7119a216c2ca8df50c660672006c223001201242b7831100b21434006848101760dbc692826f00d6004c37d802304460024024856f06220164286800d090202ec1b78d2504de01ac2e580130c121bec20a83c1299e00948d38f4d183a1cfc09990ac804b012415080090042009406e80af00e900961b4831100b20f0401085e9004a087c01c923513f64332025c1d9019100e620a82570b9e0764ab98a730e7e0272012c5e9062201641e08263004244ac2e8860311be4a5cacf90a104ae3eca009c31100b20f040108013299e009405a8097011100968d39199215e494c88840138df60c4402c83c10042009405291a91e9a469c8cc90af0baa03d2006c31100b2143437d8009009215bc01085c10d16171493f86c30dce08cc0bd80732c420934025800d002610141df84830866008c012803901ce02948d491911e9a469c7f6817f215d02960108149100100e690492070e924652012c02120e202947d14023862201641e082630042008c012959f252e237c01c907f20a2355484a82571f5900e6073814909650096010802501ce42cc869874921a1008e0108023004a05247a68f1d0e923c7a012c021004a4142011c3690622016413185ed2b3e00e494b822b11be0f040588fe720fe008c81040b1a34e4a5406e407380921b0c373831100b21434004856f046605ec34585c101761bec11082a10782098c3468f37051e01cc05885d5017a086c06583690bda567c94f862d11ad032e18880590782032c7b792531e59032e18880590782008407a81490ab902f605e8f1904aa3bb205ec149206102c601080b12066052478e40b18042) (q (ReplayFast.packedGroup 6 0x223c00240a997920012052c3ab0009028e57883108143164c188409d846e001204dcf29062102663468310812f41641884093862234940024091854211a2046ca9b0621022e121831081130a84b79408585425f9a040c2a11bed01fe401831080fb1fc4002407b9406001203bc287000901d6150983080e75af4002406da4fe0012033c2a124ed0186497831080bf0a14002405d8582001202cc223000901561358310809b0b1c002402f8d860012014c2210009009618d8025062200bc26f8003000e01f487c82a100520a840888036805f00941508280804b0014188804d000e0154283800309be0c6c87c82c70ac601e415c822302260b1401283e107265e348208557269e2e3c5db94eb19f10096026800309be001418880070636015487c82c70ac6462cb3986fb0572088c0898221058a0f0464b83dd06de0584012834500ae4104bc88557005e15bcb90405780f2459c8a99165214a458c2ea86b106d217b4313821b2ae50096283831106360d24029943b048201fc4a985cb0f161aa4235802520825e442cd8b8f27322eda02ac0050622013400380030572088c089800a809b0f9c00282c5058e1c6c18882b90446044c026800b0136027a005cb9f0015013600282c7058a325cbf4804d00ba457c6f79167208612a4204404d973e027a024c01d2d5a00aa022c01d2d45010ebf4866a807f01e40238b9f02ee06141a9403980060072005c5072c52002c03c803f00722e3a01fc0790072159a01ed1d7313900ee26f807908ae2e7c82086c50a1a0dd4c068961031e234c2ab885f005a00ba004c425001100e6095888d17f62e6c5f486b71949006e0a48107021e035406880ab003500de8af8011208500d603d83c10c66083c2ad814d12ce265c040807727a6114c3278651119202a419685d10c06207409d88e680670544c97402380220c444a88aad0046045c05f918d02660f82017c4bf176900b626b82e51719008e008811709be04042b9801d0622254405f8aad024e036403c8baf2d7205aa008c0112c16008a008c0110622001c001800509be00b4b7985132a320fd42e4402d80220c44003955113d2000c26f81010a1a00b4017801380f253ac009816b0f362eea017c005056200a621496fc8047004418880072aa227a4001800509be0404011850d005200b44f996fd066a5e42016c6ed005e1062014c00100f245f48bf86770026049c07494ea8047000cb7991668023582c01186fb00f6001426f918b002200a427f97d300561b041a089f28053047c2888215009900461888023023e55444f48df10df601ec00284df020207cc062826901d22a1c017945d13be54ec2db8e350c1e3d340088f83111200a2015c07908aa5c042fe80f7177500a603c878f004e01e4a75804702d60d52013cbaf197a07d2011c573003a1b2c28b96f3004e249c4768022804f0074b7993832e62247a011d4f3089a02ca00fc50b003d00864e68bb4803f143c3d1801f00460b2c0104023b0d200f401d8215056a1512010d18b1b55007e28787a32aa20ef460880fc803b016418840178eee3e3a003c02100f2143c28484df003a001c5f68be506c22f7436c82070ca62ed4a08834d0a3e581c9da81031d1d001e00e80170042001c287850909be007cb798b9f2d7a0a1c22c8221044602fc40186c706423a2c0ac859d0ad60f744a38095047e090c39d8582803f01e40a280230ae2009c0148355176e081c35b801f1d6e1c2c5dc4029804e01e40a285c30a3e081c42c942f121e01145ef402780f205141a98bbf17c6081ca1783628047014c01195dd177d008e0308053004602fc012c10d2085008e1e38079028a008c36c8b988047014c08694eb0d6e55fa00ec0210a12143c00b94d107264aec011802507ba007402a85f1086a023200ec0210a1e001c00b94d10cde377c01285090726008c1ee80850b3a15c4597801d00c1008e5da809317d900768a882cb0fe9005e261802100f2001c28785090782098c4ca80170cd218c4274924702fa433400e8edd0b5a236c1ee9751042a010c06f40178042143c28489950986001c00b8373004a0f74be840178042143c28489950986001c2d683dd12664c04913826f0b3a5f649784007800e143c6fd841f2952008c01685090042005c0508995090e00ccc5292ff2576486a00bc0070a1e1b2ca548023005a14241f09311002e065c22897510442425a012c293173d005e01683e10a1e37ec20f86cb0a1208549f78571013202443aa876d088605b471082e70825001e011850f0042005c013800727de15c404c80910ede249c5cf89452de5001e01381810a1e01b428483c10042137c01280f1005205140158bb528222fb45f283610a5e0cd40034025804e143c0118017005a1424010899507f200ccc52802480670484243802d1b3e03fc02f8416804f02842878023005a01b42848021186a01e40298027176a0d84c4e90bf2fc22f9c6ef8bdc804f01840c982cc804700cc013802d0a1202840cb8c35006a008c2b58024804700d40198c35032e0d24013802d0a12008c2498483083a4eaa01ac033014230d42288197004e00b42878509004252a41f083bf25760a4c21b8b9f023100cec0285090376009c01681b5092612140c083c1011500ae014941117da2f945da8361028a0bb4bf08006804f00b428785090042) (ReplayFast.packedGroup 5 0x160078235004a001457f809d2c160174030850f046a00941f38c970a9607b2002c00f046a00940028003002a1c6cb05801fa11a63940c140058a0e00a40078235004a001438d9339024600848208557289a232c46388d31152222c42f801f1b760f8a00fc45700ba01e41c98ddb003e0eb41d2808d005a2eca00fc45720822694041808e800b003c11a802507ca02ec37d83c10a1a006c0108023000a007c1bb87730062029c242824503ee070c03885eb0ae9008e26f807908ae41042839651118e222c46588a906de408c1c9808f1bb60b945ca401f89be01e40078235004a006c82085072ca2232c45480210a1a0f842908393011e506402980230326029a00dc029017608d40398077017e006422c807b0132048c05483dd23d2462c058804b088e5722007c01d001e006c5cf801f17222f3c00e86db00f22ebc182851f10b2243c95f8bc4803f00745cf81368037006470d84d300be0b8a00cc02900ee01fc02c8073015e251c04a808b0082028a007c01d0032012427f800f029e457a007c01d00f20064024878f09fe021c1f284df001e2ebc5c88bc7004e2f14104979910b222a442089d30262125c24e82fe801f3cf4007804706c1006600e8019010e5ae46f8802115c6003e6f884ff0f4602ec0148059001e582c01783750e22013402e801b0142026c5aa8480803706dc0328da300a64c8c6a2818909d1003e6f884ff0f46462c007801f1bf9003e6fe8159001e36aa00cc029003a01e428380450036115c820879b00d25ab499c871b014a0be4b2880210726234c00c885f0107506402980ab005901a60228df11bfa007400d80790a0e410422b85110042155c02280690d56114c318805d2c1637c426f9651118e222c3cd8001017600a41c984c71bb6006404d9419036e01ac02983b11f622f42034cdf11bfa131c0c6401b803a02ec01480790dda280405f80e92fa601cc05a807700be39cc04b827b00ba03840f581e517de02c4034822f2316256cb50866b00a603bc58182fb286e2e8200cc0792ca223343eb88cb10f21fa44c28987008e020c00c99270035011600e80452d720122022c01d17962ebca0c80532fa602cc5f78ba30089021e09180ce809f024484582af0f22020a01dd0430222410c671946f1e7a436c57d8fd92c6608740858105009e021a002c03b0009030e197831081770c4405d8004802b005418840bf862202fc00240c18542145a006c00d062100461508010800f001c1884037854200da028c051000902f615082c280d701ac0024095812a001205bc329000902d606b800481671afc00240b192de0c42057c93d062102b615081c68157))) (q (ReplayFast.packedGroup 4 0x9400b801500520164003915f1e7a016c1e080030012196c009886f07ae02dc0964019801a003c005800700b200a403797e910de0f9a006c00f0016001c02d8005004a003402c8007013e004c9c483e68027001c8af97e9007a44d2006c00f0016001c02d8025000a2e7c028951900e601dc05f80590052006c02e941108b260d42488043192d002e000800d001e00940058015142d000e001809e80170014006800b2a321c72006c0050002003c01280130032003200dc8630146038a00cc05d2c161aac00a850700de01f4be1854105b20bf403184531a71003600283e50026005402c8001001e0094006806f0126006417e80631a720ecc063803519920d64a50819500da13dc0cd80b88033004c00a8001001e009400680bf003d004e02c80050a0e003c03c849b173e5c8ca8c807300322fcc1c99651118e222c6ed87b50cb23e7c0458094801b00140078003173e006400184df07260032002c00f000a004c57f850f002f582c04f4013800a3cf4009871b22be582c0194013800a00a402c800f046a009405d86fb0006143400d80132c16017400b83dd00461f7200bc37506de005c03583250135008e1ba850d0a82213c08a4013800600941e08927002615043b98057314d004e00184df124e1504c5380210202004a010c9cf014d) (q (ReplayFast.packedGroup 3 0x2248af8f3d2faa2ebc042984329c6052c41d82b6800b000c6ca80010e3651a4b0583e7013e0074c8f871b0d5e0014a628a0101d2030c15e97c3009e461a000c0030012002c0038001004a52e40038001007202246ca8011014e249c2a080ad208a629a005c009000600e426f94830112002c5e78baf17220214c2182ba8017022401f8f3c8013000c6ca80390022030400480070a1a009400594690e261d4c03a8123017a08cc0028055010200ea005c129124e00842a098a68013000c6ca803909be00240438005006e5cc40888bc4801300e400184df00563bec002c0672df9000e00c800d001e002c003805b000a) (ReplayFast.packedGroup 0 0x1000a000c6ca83e7003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39053 : (runProg 6 (evenMask 217) (s39053,get4 s39053 0) p39053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h62 h76 h82 h84 h86 h88 h92 h96 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39053 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,Z6996,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4532 u96 96),(R (R Z7778 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1901,Z5421,Z1901,Z1901⟩,⟨(R Z2670 u20 20),(R (R Z6142 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z263,Z3665,Z7158,Z263⟩,⟨Z1259,(R Z4796 u86 86),Z1259,Z1259⟩,⟨(R Z2130 u106 106),Z5556,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6540,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3842,Z7474,Z459⟩,⟨Z1471,(R Z5084 u86 86),Z1471,Z1471⟩,⟨(R u12 Z2260 12),(R (R Z5710 u96 96) u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3086,(R Z6729 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z671,(R Z4264 u86 86),Z7688,Z671⟩,⟨Z1736,(R Z5332 u86 86),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5829,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R (R Z7021 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4604,(R (R Z7802 u40 40) u104 104),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1934,(R Z5462 u96 96),Z1934,Z1934⟩,⟨(R u113 Z2745 113),(R Z6304 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3710,(R Z7330 u83 83),(R Z297 u86 86)⟩,⟨Z1288,(R Z4831 u106 106),Z1288,Z1288⟩,⟨Z2148,Z5582,Z2148,Z2148⟩,⟨(R u113 Z2953 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3875,Z7603,(R (R Z509 u76 76) u106 106)⟩,⟨Z1503,Z5123,Z1503,Z1503⟩,⟨Z2314,(R Z5730 u96 96),Z2314,Z2314⟩,⟨Z3124,(R (R Z6781 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨Z704,Z4316,(R (R Z7712 u40 40) u104 104),Z704⟩,⟨Z1789,(R (R Z5352 u86 86) u96 96),Z1789,Z1789⟩,⟨(R Z2501 u104 104),Z5860,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3295 127),Z6891,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3575,(R Z7108 u92 92),(R u12 Z146 12)⟩,⟨Z1064,(R Z4663 u106 106),(R (R (R Z7827 u40 40) u104 104) u116 116),Z1064⟩,⟨Z1970,Z5504,Z1970,Z1970⟩,⟨(R Z2800 u126 126),Z6410,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z3741,(R Z7368 u83 83),(R u79 Z343 79)⟩,⟨(R u82 Z1323 82),Z4860,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2211,Z5614,Z2211,Z2211⟩,⟨Z2989,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z568 12),Z3996,(R Z7642 u92 92),(R u12 Z568 12)⟩,⟨(R u62 Z1519 62),(R Z5146 u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2348,Z5757,Z2348,Z2348⟩,⟨(R u62 Z3186 62),(R (R Z6824 u68 68) u92 92),(R u62 Z3186 62),(R u62 Z3186 62)⟩⟩,⟨⟨Z720,(R Z4379 u96 96),(R (R Z7734 u40 40) u104 104),Z720⟩,⟨Z1818,(R Z5373 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2531 113),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R Z6929 u83 83) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3620,Z7133,(R u65 Z232 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4757 u96 96),Z7851,(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5534 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6480 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R Z7429 u92 92),(R u1 Z408 1)⟩,⟨(R u12 Z1397 12),Z4890,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2243,(R Z5655 u96 96),Z2243,Z2243⟩,⟨(R u63 Z3035 63),Z6696,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4128 u86 86),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5174 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u62 Z2365 62),Z5783,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u63 Z3235 63),(R Z6844 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4464,Z7754,(R u15 Z741 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5394 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2575 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z6977 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7000,(R u65 Z21 65)⟩,⟨(R u15 (R u12 Z764 12) 15),(R Z4548 u96 96),Z7786,(R u15 (R u12 Z764 12) 15)⟩,⟨Z1913,Z5429,Z1913,Z1913⟩,⟨Z2700,Z6156,Z2700,Z2700⟩⟩,⟨⟨Z270,Z3677,Z7163,Z270⟩,⟨Z1265,Z4813,Z1265,Z1265⟩,⟨Z2135,Z5562,Z2135,Z2135⟩,⟨(R (R Z2906 u104 104) u116 116),Z6548,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u12 Z470 12),Z3854,(R Z7487 u116 116),(R u12 Z470 12)⟩,⟨Z1482,Z5093,Z1482,Z1482⟩,⟨Z2273,(R Z5714 u96 96),Z2273,Z2273⟩,⟨Z3094,(R Z6738 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z688,(R (R Z4272 u86 86) u96 96),Z7693,Z688⟩,⟨(R Z1759 u106 106),(R Z5337 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,Z7032,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z4624 u106 106),Z7811,(R Z938 u20 20)⟩,⟨Z1944,Z5469,Z1944,Z1944⟩,⟨Z2756,Z6320,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R (R Z7339 u83 83) u92 92),(R u15 Z302 15)⟩,⟨Z1294,(R Z4838 u96 96),Z1294,Z1294⟩,⟨Z2152,(R Z5598 u96 96),Z2152,Z2152⟩,⟨Z2961,Z6624,Z2961,Z2961⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3880,(R (R Z7616 u40 40) u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u62 Z1507 62),Z5128,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2319,(R (R Z5735 u96 96) u106 106),Z2319,Z2319⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z6789 u68 68),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨Z708,Z4332,(R (R Z7716 u40 40) u104 104),Z708⟩,⟨Z1798,(R Z5359 u86 86),Z1798,Z1798⟩,⟨(R Z2505 u104 104),(R Z5954 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3589,(R Z7114 u92 92),(R Z164 u20 20)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4680,(R (R (R Z7831 u40 40) u104 104) u116 116),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1974 u104 104),(R Z5514 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2804 u86 86) u126 126),Z6444,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z353,Z3759,(R (R (R Z7379 u40 40) u83 83) u104 104),Z353⟩,⟨Z1333,Z4865,Z1333,Z1333⟩,⟨Z2219,Z5623,Z2219,Z2219⟩,⟨(R Z3013 u126 126),(R (R Z6649 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u12 Z579 12),Z4012,(R Z7647 u92 92),(R u12 Z579 12)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),Z5153,(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨Z2352,Z5766,Z2352,Z2352⟩,⟨(R u62 Z3195 62),(R Z6829 u68 68),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4396 u106 106),Z7739,(R u15 Z726 15)⟩,⟨Z1826,(R Z5377 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2537 113),(R Z6026 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R (R Z6939 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3637,Z7139,(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4762,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R Z5538 u96 96),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z6490 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3810,(R (R Z7437 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u12 Z1404 12),Z4901,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2248,(R Z5661 u96 96),Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z6712,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4148 u96 96),(R Z7673 u92 92),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5187,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2370,(R Z5796 u106 106),Z2370,Z2370⟩,⟨(R u63 Z3244 63),(R Z6850 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4484,(R Z7760 u116 116),(R u79 Z745 79)⟩,⟨Z1871,(R (R Z5399 u86 86) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6084,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z6981 u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7011,(R u65 Z27 65)⟩,⟨(R u15 Z768 15),Z4568,(R Z7794 u116 116),(R u15 Z768 15)⟩,⟨Z1922,(R Z5443 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2727 113),Z6168,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z282,Z3684,(R Z7167 u116 116),Z282⟩,⟨Z1273,(R Z4819 u106 106),Z1273,Z1273⟩,⟨Z2140,(R Z5568 u106 106),Z2140,Z2140⟩,⟨(R u49 Z2927 49),Z6562,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3861,Z7579,(R u12 Z475 12)⟩,⟨Z1494,(R Z5104 u96 96),Z1494,Z1494⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5719 u96 96),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3100,(R Z6744 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z692,(R (R Z4285 u86 86) u106 106),Z7697,Z692⟩,⟨(R Z1763 u106 106),(R Z5342 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2454,(R Z5843 u106 106),Z2454,Z2454⟩,⟨(R u63 (R u62 Z3267 62) 63),(R Z6880 u68 68),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R (R (R Z7061 u40 40) u83 83) u104 104),(R u65 Z70 65)⟩,⟨Z1025,Z4640,(R (R Z7819 u40 40) u104 104),Z1025⟩,⟨Z1956,(R Z5481 u106 106),Z1956,Z1956⟩,⟨(R u62 Z2767 62),Z6328,(R u62 Z2767 62),(R u62 Z2767 62)⟩⟩,⟨⟨(R u15 Z317 15),Z3725,(R (R (R Z7346 u40 40) u83 83) u104 104),(R u15 Z317 15)⟩,⟨Z1301,(R Z4850 u96 96),Z1301,Z1301⟩,⟨Z2156,(R Z5603 u96 96),Z2156,Z2156⟩,⟨(R u62 Z2971 62),(R (R Z6632 u40 40) u104 104),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u15 Z531 15),Z3884,(R Z7633 u92 92),(R u15 Z531 15)⟩,⟨Z1511,Z5135,Z1511,Z1511⟩,⟨Z2330,(R Z5743 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z6812 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,(R Z4343 u106 106),(R Z7724 u116 116),Z712⟩,⟨Z1808,(R (R Z5364 u86 86) u96 96),Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R Z5978 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3596,(R (R Z7121 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1084,Z4700,Z7838,Z1084⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R Z6456 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3763,(R Z7386 u83 83),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,Z4878,Z1343,Z1343⟩,⟨Z2230,(R Z5636 u106 106),Z2230,Z2230⟩,⟨(R (R Z3017 u106 106) u126 126),Z6656,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u12 Z585 12),Z4028,(R Z7651 u92 92),(R u12 Z585 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5158 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u62 Z2356 62),(R Z5771 u106 106),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3199 62),(R Z6834 u68 68),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u15 Z731 15),Z4432,Z7744,(R u15 Z731 15)⟩,⟨Z1833,(R Z5382 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2543 49),Z6050,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,Z6962,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z250,Z3644,Z7143,Z250⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4785 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2099,Z5543,Z2099,Z2099⟩,⟨Z2855,(R (R Z6507 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R Z7446 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R u12 Z1413 12),(R Z5076 u86 86),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2252 12),(R Z5673 u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3057 127),(R Z6720 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,(R Z7680 u92 92),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5319 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2389,(R Z5800 u106 106),Z2389,Z2389⟩,⟨(R u127 Z3250 127),(R Z6854 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4504,Z7764,(R u79 Z750 79)⟩,⟨Z1886,(R Z5405 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z6094,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,Z6986,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3524,(R (R Z7017 u40 40) u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z810 u76 76) u96 96),Z4584,(R (R Z7798 u40 40) u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨Z1930,(R Z5456 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2738 113),(R Z6280 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z291,Z3703,(R (R Z7295 u83 83) u92 92),Z291⟩,⟨(R Z1283 u81 81),Z4823,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2144,Z5574,Z2144,Z2144⟩,⟨(R u113 Z2943 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z502,Z3866,Z7588,Z502⟩,⟨Z1499,Z5112,Z1499,Z1499⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5723 u96 96),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3120 u92 92),(R (R Z6764 u68 68) u83 83),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z696,(R Z4300 u86 86),Z7704,Z696⟩,⟨Z1782,(R Z5346 u86 86),Z1782,Z1782⟩,⟨(R Z2478 u40 40),(R Z5848 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3271 63),(R Z6885 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,Z7077,(R u1 Z104 1)⟩,⟨Z1046,(R Z4657 u106 106),(R (R Z7823 u40 40) u104 104),Z1046⟩,⟨Z1960,(R Z5489 u106 106),Z1960,Z1960⟩,⟨(R u62 Z2773 62),Z6342,(R u62 Z2773 62),(R u62 Z2773 62)⟩⟩,⟨⟨(R u79 Z334 79),Z3735,(R Z7352 u83 83),(R u79 Z334 79)⟩,⟨(R u82 Z1319 82),(R Z4855 u96 96),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2162,Z5608,Z2162,Z2162⟩,⟨(R u62 Z2978 62),(R (R Z6638 u40 40) u104 104),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3946 u106 106),(R Z7638 u92 92),(R u79 Z556 79)⟩,⟨(R u62 Z1515 62),(R Z5140 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2343,(R Z5748 u96 96),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4356,Z7729,Z716⟩,⟨Z1813,(R (R Z5368 u86 86) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2526 113),(R Z5990 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z6922 u83 83),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3616,Z7128,(R u65 Z221 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4721,(R Z7846 u116 116),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2001 u40 40),Z5528,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2823 63),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3769,Z7412,(R u88 Z382 88)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4884 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2238,Z5648,Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u12 Z590 12),Z4040,(R Z7663 u92 92),(R u12 Z590 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5162,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2361,Z5777,Z2361,Z2361⟩,⟨(R u62 Z3203 62),(R Z6839 u68 68),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨(R u15 Z736 15),Z4448,(R (R Z7750 u40 40) u104 104),(R u15 Z736 15)⟩,⟨(R Z1843 u40 40),(R Z5387 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2549 49),Z6058,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z6971 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z258,Z3654,(R (R Z7154 u40 40) u104 104),Z258⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4790 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2108,Z5548,Z2108,Z2108⟩,⟨(R Z2880 u40 40),(R Z6522 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,(R (R Z7469 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1455,(R Z5080 u86 86),Z1455,Z1455⟩,⟨Z2256,(R Z5691 u106 106),Z2256,Z2256⟩,⟨Z3068,(R Z6725 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4176,(R Z7684 u92 92),(R u79 Z658 79)⟩,⟨Z1723,(R Z5328 u86 86),Z1723,Z1723⟩,⟨(R Z2398 u126 126),(R Z5819 u106 106),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3254 127),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4519 u96 96),(R (R Z7769 u40 40) u104 104),(R u79 Z754 79)⟩,⟨Z1896,(R Z5412 u86 86),Z1896,Z1896⟩,⟨Z2658,(R Z6122 u92 92),Z2658,Z2658⟩,⟨Z3458,Z6991,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z6997,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4536 u96 96),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z761 15)⟩,⟨Z1905,(R Z5424 u106 106),Z1905,Z1905⟩,⟨(R Z2671 u20 20),(R (R Z6143 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z264,Z3666,Z7159,Z264⟩,⟨Z1260,(R Z4797 u86 86),Z1260,Z1260⟩,⟨(R Z2131 u106 106),Z5557,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6542 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u12 Z460 12),Z3843,Z7479,(R u12 Z460 12)⟩,⟨Z1478,(R Z5085 u86 86),Z1478,Z1478⟩,⟨(R u12 Z2261 12),(R Z5711 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3087,(R Z6730 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z676,(R Z4268 u86 86),Z7689,Z676⟩,⟨Z1737,(R (R Z5333 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5832,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,(R Z7028 u116 116),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4608,Z7803,(R u84 (R u82 Z905 82) 84)⟩,⟨Z1941,Z5464,Z1941,Z1941⟩,⟨Z2750,Z6308,Z2750,Z2750⟩⟩,⟨⟨(R Z298 u86 86),Z3715,(R (R Z7332 u83 83) u92 92),(R Z298 u86 86)⟩,⟨Z1289,Z4834,Z1289,Z1289⟩,⟨Z2149,Z5584,Z2149,Z2149⟩,⟨(R u113 Z2955 113),Z6608,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3876,(R (R Z7612 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R u62 Z1504 62),Z5124,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2315,(R (R Z5732 u96 96) u106 106),Z2315,Z2315⟩,⟨(R u63 (R u62 Z3125 62) 63),(R Z6782 u68 68),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨Z705,Z4320,(R (R Z7713 u40 40) u104 104),Z705⟩,⟨Z1791,(R Z5353 u86 86),Z1791,Z1791⟩,⟨(R Z2502 u104 104),Z5863,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3296 127),Z6892,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z148,Z3578,(R (R (R Z7111 u40 40) u92 92) u104 104),Z148⟩,⟨Z1065,(R Z4664 u106 106),(R (R Z7828 u40 40) u104 104),Z1065⟩,⟨(R Z1971 u104 104),(R Z5510 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6412,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),Z3746,(R (R (R Z7370 u40 40) u83 83) u104 104),(R u79 Z344 79)⟩,⟨Z1324,(R Z4861 u106 106),Z1324,Z1324⟩,⟨Z2212,Z5615,Z2212,Z2212⟩,⟨Z2995,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u12 Z569 12),Z4000,(R Z7644 u92 92),(R u12 Z569 12)⟩,⟨(R u62 Z1520 62),Z5148,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2349,Z5758,Z2349,Z2349⟩,⟨(R u62 Z3191 62),(R (R Z6825 u68 68) u92 92),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z721,Z4381,Z7735,Z721⟩,⟨Z1820,(R Z5374 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2532 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z6930 u83 83),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3632,(R Z7134 u116 116),(R u65 Z233 65)⟩,⟨Z1129,Z4758,(R Z7852 u116 116),Z1129⟩,⟨(R Z2025 u104 104),(R (R Z5535 u96 96) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6482 u92 92) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3795,(R (R Z7431 u92 92) u116 116),(R u1 Z411 1)⟩,⟨Z1398,Z4894,Z1398,Z1398⟩,⟨Z2245,(R (R Z5656 u96 96) u106 106),Z2245,Z2245⟩,⟨(R u63 Z3036 63),Z6700,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4132,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5175 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2366,Z5784,Z2366,Z2366⟩,⟨(R u63 Z3237 63),(R Z6846 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4472 u96 96),Z7755,(R u79 Z742 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5395 u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6075 u40 40) u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3420,(R Z6978 u92 92),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7006 u116 116),(R u65 Z23 65)⟩,⟨(R u15 (R u12 Z765 12) 15),Z4556,(R Z7788 u116 116),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1918,(R Z5432 u96 96),Z1918,Z1918⟩,⟨(R u49 Z2706 49),(R Z6158 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z272,Z3680,(R Z7164 u116 116),Z272⟩,⟨Z1267,(R Z4815 u96 96),Z1267,Z1267⟩,⟨Z2137,Z5563,Z2137,Z2137⟩,⟨Z2912,Z6552,Z2912,Z2912⟩⟩,⟨⟨(R u12 Z471 12),Z3858,Z7488,(R u12 Z471 12)⟩,⟨Z1490,Z5094,Z1490,Z1490⟩,⟨Z2274,(R Z5715 u96 96),Z2274,Z2274⟩,⟨Z3095,(R Z6739 u68 68),Z3095,Z3095⟩⟩,⟨⟨Z689,(R Z4276 u86 86),(R Z7694 u116 116),Z689⟩,⟨(R Z1760 u106 106),(R Z5338 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z6876 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3540,(R Z7034 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z940 u20 20),Z4628,Z7813,(R Z940 u20 20)⟩,⟨(R Z1948 u40 40),Z5471,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2757,(R (R Z6322 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z305 15),Z3721,(R (R Z7341 u83 83) u92 92),(R u15 Z305 15)⟩,⟨Z1295,Z4839,Z1295,Z1295⟩,⟨Z2153,(R Z5599 u96 96),Z2153,Z2153⟩,⟨Z2965,Z6628,Z2965,Z2965⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3881,(R (R Z7617 u40 40) u104 104),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1508,Z5129,Z1508,Z1508⟩,⟨Z2326,(R (R Z5736 u96 96) u106 106),Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z6808 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z709,Z4336,(R (R Z7717 u40 40) u104 104),Z709⟩,⟨Z1799,(R Z5360 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2509 49),(R Z5958 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z194,Z3591,(R Z7116 u92 92),Z194⟩,⟨(R (R Z1072 u81 81) u86 86),Z4684,(R (R Z7832 u40 40) u104 104),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1975,Z5515,Z1975,Z1975⟩,⟨(R (R Z2805 u86 86) u126 126),Z6448,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z354,Z3760,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z354⟩,⟨(R u82 Z1334 82),Z4866,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2223,Z5630,Z2223,Z2223⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z6650 u40 40) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u12 Z580 12),Z4020,(R Z7648 u92 92),(R u12 Z580 12)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z5154,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨Z2353,(R Z5768 u106 106),Z2353,Z2353⟩,⟨(R u62 Z3196 62),(R Z6830 u68 68),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R u15 Z727 15),Z4407,Z7740,(R u15 Z727 15)⟩,⟨Z1827,(R Z5378 u86 86),Z1827,Z1827⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6028 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3375,Z6945,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z244,Z3639,Z7140,Z244⟩,⟨(R u88 Z1159 88),Z4763,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R Z5539 u96 96),Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R Z6492 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3811,Z7438,(R u1 Z426 1)⟩,⟨(R u12 Z1406 12),(R Z5073 u86 86),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2249 12),Z5663,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3050 127),(R Z6713 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4152,(R Z7674 u92 92),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5188,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2376,(R Z5797 u106 106),Z2376,Z2376⟩,⟨(R u63 Z3247 63),(R Z6851 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4488 u106 106),Z7761,(R u79 Z747 79)⟩,⟨Z1873,(R (R Z5400 u86 86) u106 106),Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z6088,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z6982,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,Z7012,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4572,(R Z7795 u116 116),(R u79 Z786 79)⟩,⟨Z1923,(R Z5447 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z6256 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3686,Z7169,Z284⟩,⟨Z1274,Z4820,Z1274,Z1274⟩,⟨Z2141,(R Z5569 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2930 49),Z6564,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z478,Z3862,(R (R Z7581 u40 40) u104 104),Z478⟩,⟨Z1495,Z5105,Z1495,Z1495⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5720 u96 96),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3109,(R (R Z6745 u68 68) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z693,(R (R Z4288 u86 86) u106 106),(R (R Z7698 u40 40) u104 104),Z693⟩,⟨Z1765,(R Z5343 u86 86),Z1765,Z1765⟩,⟨(R Z2475 u40 40),(R Z5844 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z6881 u68 68) u116 116),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3557,(R Z7066 u83 83),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1026,Z4644,(R (R (R Z7820 u40 40) u104 104) u116 116),Z1026⟩,⟨Z1957,Z5484,Z1957,Z1957⟩,⟨(R u62 Z2768 62),Z6332,(R u62 Z2768 62),(R u62 Z2768 62)⟩⟩,⟨⟨(R u15 Z320 15),Z3726,(R Z7347 u83 83),(R u15 Z320 15)⟩,⟨Z1304,(R Z4851 u96 96),Z1304,Z1304⟩,⟨Z2157,(R Z5604 u96 96),Z2157,Z2157⟩,⟨(R u62 Z2972 62),(R (R Z6634 u40 40) u104 104),(R u62 Z2972 62),(R u62 Z2972 62)⟩⟩,⟨⟨(R u79 Z550 79),Z3885,(R Z7635 u92 92),(R u79 Z550 79)⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2338,(R Z5744 u96 96),Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,(R Z4344 u106 106),Z7726,Z713⟩,⟨Z1810,(R (R Z5365 u86 86) u96 96),Z1810,Z1810⟩,⟨(R u49 Z2522 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,(R Z6919 u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3613,Z7123,(R u1 Z211 1)⟩,⟨Z1085,Z4704,Z7839,Z1085⟩,⟨Z1990,Z5519,Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R Z6464 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3764,(R Z7387 u83 83),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,Z4879,Z1364,Z1364⟩,⟨Z2235,Z5640,Z2235,Z2235⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z586 12),Z4032,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u12 Z586 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5159,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u62 Z2358 62),(R Z5772 u106 106),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3200 62),(R Z6835 u68 68),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R u15 Z732 15),Z4436,Z7746,(R u15 Z732 15)⟩,⟨Z1834,(R (R Z5383 u86 86) u106 106),Z1834,Z1834⟩,⟨(R u49 Z2544 49),Z6052,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R (R Z6964 u40 40) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z251,Z3645,(R (R Z7145 u40 40) u104 104),Z251⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4786 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2102,(R Z5544 u106 106),Z2102,Z2102⟩,⟨Z2859,(R (R Z6508 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R (R Z7454 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R Z1416 u20 20),(R (R Z5077 u86 86) u96 96),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2253,Z5676,Z2253,Z2253⟩,⟨(R u127 Z3061 127),(R Z6721 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4164 u106 106),(R Z7681 u92 92),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5320 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5811,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3251 127),(R Z6855 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4508,Z7765,(R u79 Z751 79)⟩,⟨Z1892,(R Z5406 u86 86),Z1892,Z1892⟩,⟨(R (R Z2645 u83 83) u116 116),Z6096,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3452,Z6988,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3525,(R (R Z7018 u40 40) u104 104),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4592,(R (R Z7799 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,(R (R Z5457 u96 96) u106 106),Z1931,Z1931⟩,⟨(R u113 Z2739 113),(R Z6288 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3704,(R Z7296 u83 83),(R Z294 u86 86)⟩,⟨(R Z1285 u81 81),Z4824,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2145,Z5578,Z2145,Z2145⟩,⟨(R u113 Z2946 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3868,(R (R Z7590 u40 40) u104 104),(R Z506 u76 76)⟩,⟨Z1500,Z5113,Z1500,Z1500⟩,⟨Z2295,(R (R Z5725 u96 96) u106 106),Z2295,Z2295⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z697,(R Z4303 u86 86),(R (R Z7705 u40 40) u104 104),Z697⟩,⟨Z1783,(R Z5348 u86 86),Z1783,Z1783⟩,⟨(R Z2479 u40 40),(R Z5850 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3272 63),Z6888,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7079 u116 116),(R u65 Z127 65)⟩,⟨Z1048,(R Z4659 u106 106),(R (R (R Z7824 u40 40) u104 104) u116 116),Z1048⟩,⟨Z1967,(R Z5490 u106 106),Z1967,Z1967⟩,⟨Z2776,Z6348,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z335 79),Z3737,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u79 Z335 79)⟩,⟨Z1320,(R Z4856 u96 96),Z1320,Z1320⟩,⟨Z2189,Z5609,Z2189,Z2189⟩,⟨Z2981,(R (R Z6639 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),Z3980,(R Z7639 u92 92),(R u79 Z557 79)⟩,⟨(R u62 Z1516 62),(R (R Z5141 u96 96) u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2344,(R Z5750 u96 96),Z2344,Z2344⟩,⟨(R Z3175 u126 126),(R (R Z6819 u68 68) u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z717,Z4360,(R Z7730 u116 116),Z717⟩,⟨Z1814,(R (R Z5369 u86 86) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2527 113),(R Z5992 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z6923 u83 83),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3617,(R (R Z7130 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4724,(R Z7847 u116 116),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),Z5530,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2824 63),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3773,(R Z7423 u92 92),(R u88 Z393 88)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4885 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2240,Z5650,Z2240,Z2240⟩,⟨(R u63 Z3025 63),Z6676,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z591 12),Z4044,(R Z7665 u92 92),(R u12 Z591 12)⟩,⟨(R Z1627 u24 24),Z5163,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u62 Z2362 62),Z5779,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u63 Z3232 63),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4452,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u15 Z737 15)⟩,⟨(R Z1844 u40 40),(R Z5388 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2572 113),Z6060,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z6972 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z259,Z3656,(R (R (R Z7155 u40 40) u104 104) u116 116),Z259⟩,⟨Z1235,(R (R Z4792 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2121,Z5551,Z2121,Z2121⟩,⟨(R Z2881 u24 24),Z6526,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z450 65)⟩,⟨Z1468,(R (R Z5081 u86 86) u106 106),Z1468,Z1468⟩,⟨(R u12 Z2257 12),Z5703,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3071,(R Z6726 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4180,(R (R Z7685 u92 92) u116 116),(R u79 Z659 79)⟩,⟨Z1733,(R (R Z5329 u86 86) u96 96),Z1733,Z1733⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z5820 u106 106),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3255 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4520 u96 96),Z7770,(R u79 Z757 79)⟩,⟨Z1897,(R Z5413 u86 86),Z1897,Z1897⟩,⟨Z2664,Z6126,Z2664,Z2664⟩,⟨Z3460,Z6992,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z6998 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4540 u96 96),(R (R Z7781 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1906,Z5427,Z1906,Z1906⟩,⟨(R Z2672 u20 20),(R (R Z6144 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z267,Z3668,Z7161,Z267⟩,⟨Z1262,Z4803,Z1262,Z1262⟩,⟨(R Z2133 u106 106),(R Z5559 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2889 88),(R (R Z6543 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u12 Z462 12),Z3847,Z7482,(R u12 Z462 12)⟩,⟨Z1479,(R Z5086 u86 86),Z1479,Z1479⟩,⟨(R u12 Z2262 12),(R Z5712 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3091,(R (R Z6736 u68 68) u92 92),Z3091,Z3091⟩⟩,⟨⟨Z679,(R (R Z4269 u86 86) u96 96),(R (R Z7690 u40 40) u104 104),Z679⟩,⟨Z1750,(R Z5334 u86 86),Z1750,Z1750⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5833,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6872 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z7029,(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4612,Z7807,(R u84 (R u82 Z906 82) 84)⟩,⟨Z1942,Z5465,Z1942,Z1942⟩,⟨Z2753,Z6312,Z2753,Z2753⟩⟩,⟨⟨(R Z299 u86 86),Z3716,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R Z299 u86 86)⟩,⟨Z1291,Z4835,Z1291,Z1291⟩,⟨Z2150,(R Z5587 u96 96),Z2150,Z2150⟩,⟨(R u113 Z2956 113),Z6612,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3878,(R (R Z7614 u40 40) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1505,Z5125,Z1505,Z1505⟩,⟨Z2316,(R (R Z5733 u96 96) u106 106),Z2316,Z2316⟩,⟨(R u63 (R u62 Z3126 62) 63),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨Z706,Z4324,(R (R Z7714 u40 40) u104 104),Z706⟩,⟨Z1796,(R Z5354 u86 86),Z1796,Z1796⟩,⟨Z2503,Z5864,Z2503,Z2503⟩,⟨(R u127 Z3298 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3581,(R Z7112 u92 92),(R u12 Z152 12)⟩,⟨Z1069,(R Z4668 u106 106),(R (R Z7829 u40 40) u104 104),Z1069⟩,⟨(R Z1972 u104 104),Z5511,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2802 u86 86),(R (R Z6423 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3756,(R (R (R Z7377 u40 40) u83 83) u104 104),(R u79 Z346 79)⟩,⟨(R u82 Z1331 82),Z4863,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2214,(R Z5618 u106 106),Z2214,Z2214⟩,⟨Z3006,(R (R Z6647 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u12 Z573 12),Z4004,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u12 Z573 12)⟩,⟨Z1532,Z5149,Z1532,Z1532⟩,⟨Z2350,Z5759,Z2350,Z2350⟩,⟨(R u62 Z3192 62),(R (R Z6827 u68 68) u92 92),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z722,Z4383,Z7736,Z722⟩,⟨Z1821,(R (R Z5375 u86 86) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2534 113),(R Z6022 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z6931 u83 83),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3633,Z7136,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z4759,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5536 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6486 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R Z7432 u92 92),(R u1 Z414 1)⟩,⟨(R u12 Z1400 12),Z4898,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2246 12),(R Z5659 u96 96),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 Z3037 63),(R Z6702 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4140,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u15 Z630 15)⟩,⟨Z1659,(R Z5176 u106 106),Z1659,Z1659⟩,⟨(R u62 Z2367 62),Z5786,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u63 Z3238 63),(R Z6847 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4476,Z7758,(R u79 Z743 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5397 u86 86) u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6076 u40 40) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3432,(R (R Z6979 u92 92) u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7008,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4560,Z7789,(R u15 Z766 15)⟩,⟨Z1919,(R Z5436 u106 106),Z1919,Z1919⟩,⟨(R u49 Z2707 49),Z6162,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3682,Z7165,Z275⟩,⟨Z1268,Z4816,Z1268,Z1268⟩,⟨Z2138,Z5564,Z2138,Z2138⟩,⟨(R u49 Z2920 49),Z6556,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3859,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u12 Z472 12)⟩,⟨Z1491,(R Z5095 u106 106),Z1491,Z1491⟩,⟨Z2276,(R Z5717 u96 96),Z2276,Z2276⟩,⟨Z3096,(R (R (R Z6741 u40 40) u68 68) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z690,(R Z4280 u86 86),Z7695,Z690⟩,⟨Z1761,(R Z5340 u86 86),Z1761,Z1761⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R Z6877 u68 68),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7035 u116 116),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z4632,Z7814,(R Z941 u20 20)⟩,⟨(R Z1950 u40 40),(R Z5474 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2762 62),(R (R Z6323 u40 40) u104 104),(R u62 Z2762 62),(R u62 Z2762 62)⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R Z7343 u83 83),(R u15 Z308 15)⟩,⟨Z1298,Z4845,Z1298,Z1298⟩,⟨Z2154,(R Z5600 u96 96),Z2154,Z2154⟩,⟨(R u62 Z2966 62),(R (R Z6630 u40 40) u104 104),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3882,Z7629,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u62 Z1509 62),(R Z5131 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2327,(R Z5739 u96 96),Z2327,Z2327⟩,⟨(R u63 Z3139 63),(R Z6809 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z710,Z4340,Z7718,Z710⟩,⟨Z1800,(R Z5361 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2511 49),(R Z5970 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z6898 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3594,(R Z7117 u92 92),(R u1 Z199 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4688,Z7833,(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1976 u104 104),Z5516,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2806,(R Z6450 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z374 u24 24),Z3761,(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z374 u24 24)⟩,⟨(R Z1337 u92 92),(R Z4869 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2224,(R Z5634 u106 106),Z2224,Z2224⟩,⟨(R Z3015 u106 106),(R (R Z6651 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4021 u106 106),(R (R Z7649 u92 92) u116 116),(R u12 Z581 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5155,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u62 Z2354 62),(R Z5769 u106 106),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3197 62),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u15 Z728 15),Z4424,(R (R Z7741 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1828,(R Z5379 u86 86),Z1828,Z1828⟩,⟨Z2541,Z6032,Z2541,Z2541⟩,⟨Z3378,Z6960,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z247,Z3641,Z7141,Z247⟩,⟨Z1171,Z4764,Z1171,Z1171⟩,⟨Z2084,(R Z5540 u96 96),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6494,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R Z7441 u116 116),(R u65 Z434 65)⟩,⟨Z1407,(R Z5074 u86 86),Z1407,Z1407⟩,⟨Z2250,Z5669,Z2250,Z2250⟩,⟨(R u127 Z3051 127),(R (R Z6715 u68 68) u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4153,(R Z7677 u92 92),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5316 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2378,(R Z5798 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z6852 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4492,Z7762,(R u79 Z748 79)⟩,⟨Z1874,(R (R Z5401 u86 86) u106 106),Z1874,Z1874⟩,⟨(R u49 Z2610 49),(R Z6089 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z6983,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3519,Z7014,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4576,Z7796,(R u79 Z788 79)⟩,⟨Z1924,(R Z5454 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2732 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z286,Z3688,(R Z7170 u116 116),Z286⟩,⟨Z1280,Z4821,Z1280,Z1280⟩,⟨Z2142,(R Z5570 u106 106),Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z3863,Z7584,Z484⟩,⟨Z1496,Z5106,Z1496,Z1496⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5721 u96 96),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3118 u116 116),(R Z6746 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z694,(R Z4292 u86 86),Z7699,Z694⟩,⟨Z1770,(R Z5344 u86 86),Z1770,Z1770⟩,⟨(R Z2476 u40 40),(R Z5845 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3269 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,Z7071,(R u1 Z91 1)⟩,⟨Z1039,(R Z4652 u106 106),(R (R Z7821 u40 40) u104 104),Z1039⟩,⟨Z1958,Z5486,Z1958,Z1958⟩,⟨Z2769,Z6336,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z328 79),Z3729,(R Z7349 u83 83),(R u79 Z328 79)⟩,⟨Z1307,(R (R Z4852 u96 96) u106 106),Z1307,Z1307⟩,⟨Z2158,(R Z5605 u96 96),Z2158,Z2158⟩,⟨(R u62 Z2976 62),(R (R Z6635 u40 40) u104 104),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u79 Z551 79)⟩,⟨(R u62 Z1513 62),(R Z5138 u96 96),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2339,(R Z5745 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z6816 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,Z4348,(R Z7727 u116 116),Z714⟩,⟨Z1811,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R Z5986 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R (R Z6920 u83 83) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3614,(R Z7125 u116 116),(R u1 Z212 1)⟩,⟨Z1086,Z4712,(R Z7840 u116 116),Z1086⟩,⟨Z1993,(R Z5521 u96 96),Z1993,Z1993⟩,⟨(R u63 Z2815 63),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3765,(R Z7390 u83 83),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,Z4881,Z1366,Z1366⟩,⟨Z2236,Z5643,Z2236,Z2236⟩,⟨(R u63 Z3019 63),Z6666,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u12 Z587 12),Z4033,(R Z7655 u92 92),(R u12 Z587 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5160,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2359,Z5775,Z2359,Z2359⟩,⟨(R u62 Z3201 62),(R (R Z6836 u68 68) u116 116),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u15 Z733 15),Z4440,(R (R Z7748 u40 40) u104 104),(R u15 Z733 15)⟩,⟨Z1838,(R Z5384 u86 86),Z1838,Z1838⟩,⟨(R u49 Z2546 49),(R Z6054 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R Z6968 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z255,Z3649,(R (R Z7152 u40 40) u104 104),Z255⟩,⟨(R u88 Z1218 88),(R (R Z4788 u86 86) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2104,Z5546,Z2104,Z2104⟩,⟨Z2860,Z6510,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R (R Z7461 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1447,(R Z5078 u86 86),Z1447,Z1447⟩,⟨Z2254,(R Z5689 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3062 127),(R Z6722 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4168,(R (R Z7682 u92 92) u116 116),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2396 u106 106),Z5814,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3252 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4516 u96 96),(R Z7766 u116 116),(R u79 Z752 79)⟩,⟨Z1893,(R Z5408 u86 86),Z1893,Z1893⟩,⟨Z2652,Z6098,Z2652,Z2652⟩,⟨Z3455,(R Z6989 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3528,(R (R (R Z7019 u40 40) u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4596 u106 106),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R Z5460 u96 96),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R Z6292 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z295,Z3707,(R (R (R Z7300 u40 40) u83 83) u104 104),Z295⟩,⟨(R Z1286 u81 81),(R Z4827 u96 96),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2146,Z5579,Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6584,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3873,(R Z7594 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1501,(R Z5116 u96 96),Z1501,Z1501⟩,⟨Z2300,(R Z5728 u96 96),Z2300,Z2300⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6777 u68 68) u83 83),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z702,(R Z4305 u86 86),Z7707,Z702⟩,⟨Z1786,(R Z5349 u86 86),Z1786,Z1786⟩,⟨Z2492,Z5857,Z2492,Z2492⟩,⟨(R u63 Z3273 63),(R Z6889 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R (R Z7100 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1049,(R Z4660 u106 106),(R (R Z7825 u40 40) u104 104),Z1049⟩,⟨Z1968,(R Z5491 u106 106),Z1968,Z1968⟩,⟨Z2782,(R Z6402 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z340 79),Z3738,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u79 Z340 79)⟩,⟨Z1321,(R Z4857 u96 96),Z1321,Z1321⟩,⟨Z2191,Z5611,Z2191,Z2191⟩,⟨(R u62 Z2982 62),(R (R Z6640 u40 40) u104 104),(R u62 Z2982 62),(R u62 Z2982 62)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3988 u86 86),(R (R Z7640 u92 92) u116 116),(R Z562 u76 76)⟩,⟨Z1517,(R Z5144 u96 96),Z1517,Z1517⟩,⟨Z2345,(R Z5754 u106 106),Z2345,Z2345⟩,⟨(R u62 Z3182 62),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z718,Z4364,(R Z7731 u116 116),Z718⟩,⟨Z1815,(R (R Z5370 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2528 113),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3618,Z7131,(R u65 Z226 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4752 u86 86),Z7848,(R (R Z1099 u18 18) u24 24)⟩,⟨Z2015,(R Z5532 u96 96),Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6470 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3774,(R Z7424 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1390 u92 92),(R Z4886 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,(R Z5653 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3030 63),Z6684,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z618,(R Z4125 u86 86),(R (R (R Z7667 u40 40) u92 92) u104 104),Z618⟩,⟨(R Z1628 u24 24),(R Z5165 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2363,Z5780,Z2363,Z2363⟩,⟨(R u63 Z3233 63),(R Z6842 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4456,(R (R Z7752 u40 40) u104 104),(R u15 Z738 15)⟩,⟨Z1846,(R (R Z5390 u86 86) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2573 113),Z6064,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z6974 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z261,Z3661,(R (R Z7156 u40 40) u104 104),Z261⟩,⟨Z1256,(R Z4793 u86 86),Z1256,Z1256⟩,⟨Z2122,(R Z5552 u106 106),Z2122,Z2122⟩,⟨(R (R Z2882 u24 24) u40 40),Z6528,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R (R Z7472 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1469,(R Z5082 u86 86),Z1469,Z1469⟩,⟨(R u12 Z2258 12),(R Z5708 u96 96),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3080,(R Z6727 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z660 79),Z4184,(R (R Z7686 u92 92) u116 116),(R u79 Z660 79)⟩,⟨Z1734,(R Z5330 u86 86),Z1734,Z1734⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z5821 u106 106),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3256 127),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,(R Z4524 u96 96),(R (R Z7776 u40 40) u104 104),Z758⟩,⟨Z1899,(R Z5415 u86 86),Z1899,Z1899⟩,⟨Z2668,Z6128,Z2668,Z2668⟩,⟨Z3462,Z6993,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z6999,(R u65 Z20 65)⟩,⟨(R u15 (R u12 Z763 12) 15),(R Z4544 u96 96),Z7785,(R u15 (R u12 Z763 12) 15)⟩,⟨Z1907,Z5428,Z1907,Z1907⟩,⟨(R Z2673 u20 20),Z6146,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z269,Z3672,Z7162,Z269⟩,⟨Z1264,(R Z4806 u106 106),Z1264,Z1264⟩,⟨(R Z2134 u106 106),Z5560,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2900 88),(R (R Z6544 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u12 Z463 12),Z3848,Z7485,(R u12 Z463 12)⟩,⟨Z1480,Z5092,Z1480,Z1480⟩,⟨Z2263,(R Z5713 u96 96),Z2263,Z2263⟩,⟨Z3092,(R Z6737 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z680,(R (R Z4271 u86 86) u96 96),Z7692,Z680⟩,⟨Z1751,(R Z5336 u86 86),Z1751,Z1751⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5835,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6873 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,Z7030,(R u1 Z44 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4616,Z7810,(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1943,(R Z5466 u106 106),Z1943,Z1943⟩,⟨(R u62 Z2755 62),Z6316,(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨Z300,Z3718,(R (R Z7338 u83 83) u92 92),Z300⟩,⟨Z1292,Z4836,Z1292,Z1292⟩,⟨Z2151,Z5596,Z2151,Z2151⟩,⟨(R u113 Z2958 113),Z6622,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z3879,(R (R (R Z7615 u40 40) u104 104) u116 116),Z512⟩,⟨Z1506,(R Z5127 u96 96),Z1506,Z1506⟩,⟨Z2318,(R (R Z5734 u96 96) u106 106),Z2318,Z2318⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z6788 u68 68),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨Z707,(R Z4328 u96 96),(R (R (R Z7715 u40 40) u104 104) u116 116),Z707⟩,⟨Z1797,(R (R Z5356 u86 86) u106 106),Z1797,Z1797⟩,⟨(R Z2504 u104 104),Z5869,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6895,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3586,(R Z7113 u92 92),(R u12 Z159 12)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4676,(R (R (R Z7830 u40 40) u104 104) u116 116),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1973 u104 104),Z5512,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2803 u86 86) u126 126),Z6442,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z349,Z3758,(R (R (R Z7378 u40 40) u83 83) u104 104),Z349⟩,⟨(R u82 Z1332 82),Z4864,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2217,Z5621,Z2217,Z2217⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6648 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4008 u96 96),(R Z7646 u92 92),(R u12 Z574 12)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5150 u106 106),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u62 Z2351 62),(R Z5761 u106 106),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3194 62),(R (R Z6828 u68 68) u92 92),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z723,Z4392,Z7737,Z723⟩,⟨Z1822,(R Z5376 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2535 113),(R Z6024 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z6934 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3635,(R (R Z7138 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z4761 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5537 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6488 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3800,Z7434,(R u1 Z415 1)⟩,⟨Z1401,Z4899,Z1401,Z1401⟩,⟨Z2247,(R Z5660 u96 96),Z2247,Z2247⟩,⟨(R u127 Z3045 127),(R Z6706 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4144,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5183,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2368 62),(R Z5789 u106 106),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u63 Z3241 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4480,Z7759,(R u79 Z744 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5398 u86 86) u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2594,Z6080,Z2594,Z2594⟩,⟨Z3433,(R Z6980 u92 92),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R Z7009 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4564 u106 106),(R Z7791 u116 116),(R u15 Z767 15)⟩,⟨Z1920,Z5441,Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z6164,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z277,Z3683,Z7166,Z277⟩,⟨Z1271,Z4817,Z1271,Z1271⟩,⟨Z2139,(R Z5566 u106 106),Z2139,Z2139⟩,⟨(R u49 Z2921 49),(R Z6558 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u12 Z474 12),Z3860,Z7578,(R u12 Z474 12)⟩,⟨Z1493,Z5103,Z1493,Z1493⟩,⟨Z2285,(R (R Z5718 u96 96) u106 106),Z2285,Z2285⟩,⟨Z3097,(R Z6742 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z691,(R Z4284 u86 86),Z7696,Z691⟩,⟨(R Z1762 u106 106),(R (R Z5341 u86 86) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z6878 u68 68) u116 116),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3553,Z7036,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1023,Z4636,(R (R Z7818 u40 40) u104 104),Z1023⟩,⟨Z1955,Z5477,Z1955,Z1955⟩,⟨(R u62 Z2764 62),(R (R Z6324 u40 40) u104 104),(R u62 Z2764 62),(R u62 Z2764 62)⟩⟩,⟨⟨(R u15 Z309 15),Z3724,(R Z7344 u83 83),(R u15 Z309 15)⟩,⟨Z1300,(R Z4849 u96 96),Z1300,Z1300⟩,⟨Z2155,(R (R Z5601 u96 96) u106 106),Z2155,Z2155⟩,⟨Z2968,(R (R Z6631 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3883,(R Z7630 u116 116),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u62 Z1510 62),Z5134,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2329,(R Z5740 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z711,(R Z4341 u106 106),Z7722,Z711⟩,⟨Z1801,(R (R Z5363 u86 86) u96 96),Z1801,Z1801⟩,⟨(R u49 Z2515 49),(R Z5972 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3595,Z7118,(R u1 Z200 1)⟩,⟨(R Z1075 u81 81),Z4696,Z7836,(R Z1075 u81 81)⟩,⟨Z1977,Z5517,Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R Z6454 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3762,(R (R (R Z7382 u40 40) u83 83) u104 104),(R Z375 u40 40)⟩,⟨Z1341,Z4872,Z1341,Z1341⟩,⟨Z2229,(R Z5635 u106 106),Z2229,Z2229⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z6652 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u12 Z582 12),(R Z4024 u106 106),(R Z7650 u92 92),(R u12 Z582 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5157,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2355,(R Z5770 u106 106),Z2355,Z2355⟩,⟨(R u62 Z3198 62),(R Z6833 u68 68),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4428 u96 96),Z7743,(R u15 Z730 15)⟩,⟨Z1832,(R Z5380 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2542 49),(R Z6040 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,Z6961,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z249,Z3642,(R Z7142 u116 116),Z249⟩,⟨(R Z1181 u83 83),Z4766,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2095,Z5542,Z2095,Z2095⟩,⟨(R u127 Z2852 127),(R (R Z6506 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7443,(R u65 Z437 65)⟩,⟨(R u12 Z1410 12),(R Z5075 u86 86),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2251 12),Z5670,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3056 127),(R Z6718 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4155,(R (R Z7679 u92 92) u116 116),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2383,(R Z5799 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3249 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4500,(R Z7763 u116 116),(R u79 Z749 79)⟩,⟨Z1885,(R Z5404 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R Z6090 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R (R Z6985 u40 40) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R (R Z7016 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4580,(R (R Z7797 u40 40) u104 104),(R u79 Z793 79)⟩,⟨Z1929,(R Z5455 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R Z6272 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z288,Z3697,(R Z7171 u116 116),Z288⟩,⟨(R Z1282 u81 81),Z4822,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2143,Z5573,Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z491,Z3864,Z7586,Z491⟩,⟨Z1497,Z5111,Z1497,Z1497⟩,⟨(R Z2293 u76 76),(R Z5722 u96 96),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6747 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z695,(R Z4296 u86 86),(R Z7702 u116 116),Z695⟩,⟨Z1771,(R (R Z5345 u86 86) u106 106),Z1771,Z1771⟩,⟨Z2477,(R Z5847 u106 106),Z2477,Z2477⟩,⟨(R u63 Z3270 63),(R Z6883 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R (R Z7075 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1045,(R Z4656 u106 106),(R (R Z7822 u40 40) u104 104),Z1045⟩,⟨Z1959,(R Z5488 u106 106),Z1959,Z1959⟩,⟨(R u62 Z2771 62),(R Z6338 u116 116),(R u62 Z2771 62),(R u62 Z2771 62)⟩⟩,⟨⟨(R u79 Z331 79),Z3733,(R Z7351 u83 83),(R u79 Z331 79)⟩,⟨(R Z1314 u18 18),(R Z4853 u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2159,(R Z5606 u96 96),Z2159,Z2159⟩,⟨(R u62 Z2977 62),(R (R Z6636 u40 40) u104 104),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u79 Z555 79),Z3922,(R Z7637 u92 92),(R u79 Z555 79)⟩,⟨Z1514,(R Z5139 u96 96),Z1514,Z1514⟩,⟨Z2342,(R Z5747 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6817 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4352,Z7728,Z715⟩,⟨Z1812,(R (R Z5367 u86 86) u96 96),Z1812,Z1812⟩,⟨(R u113 Z2525 113),(R Z5988 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z6921 u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3615,Z7127,(R u1 Z213 1)⟩,⟨Z1096,Z4716,Z7845,Z1096⟩,⟨(R Z1999 u40 40),(R Z5525 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2820 63),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3767,(R (R Z7395 u83 83) u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1367,(R Z4883 u106 106),Z1367,Z1367⟩,⟨Z2237,Z5647,Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z6668,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u12 Z588 12),Z4035,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u12 Z588 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5161,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u62 Z2360 62),Z5776,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3202 62),(R Z6837 u68 68),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4444 u106 106),(R (R Z7749 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R Z1840 u40 40),(R Z5386 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2547 49),(R Z6056 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,Z6969,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z256,Z3652,(R (R Z7153 u40 40) u104 104),Z256⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4789 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2107,Z5547,Z2107,Z2107⟩,⟨Z2870,Z6520,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z447 65),Z3828,Z7463,(R u65 Z447 65)⟩,⟨Z1452,(R Z5079 u86 86),Z1452,Z1452⟩,⟨(R u12 Z2255 12),(R Z5690 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u127 Z3063 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R Z7683 u92 92),(R u79 Z657 79)⟩,⟨Z1712,(R Z5327 u86 86),Z1712,Z1712⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5818 u106 106),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3253 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4517 u96 96),(R Z7767 u116 116),(R u79 Z753 79)⟩,⟨Z1894,(R Z5409 u86 86),Z1894,Z1894⟩,⟨Z2653,Z6100,Z2653,Z2653⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3530,(R (R Z7020 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4600,(R (R Z7801 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z5461 u96 96),Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R Z6302 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3708,(R Z7306 u83 83),(R Z296 u86 86)⟩,⟨(R Z1287 u81 81),Z4828,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2147,Z5581,Z2147,Z2147⟩,⟨(R u113 Z2952 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3874,(R Z7602 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1502,Z5118,Z1502,Z1502⟩,⟨Z2313,(R Z5729 u96 96),Z2313,Z2313⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6778 u68 68) u83 83),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z703,(R Z4308 u86 86),Z7708,Z703⟩,⟨Z1788,(R Z5350 u86 86),Z1788,Z1788⟩,⟨Z2493,Z5858,Z2493,Z2493⟩,⟨(R u63 Z3274 63),Z6890,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3572,(R Z7107 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨Z1063,(R Z4661 u106 106),(R (R Z7826 u40 40) u104 104),Z1063⟩,⟨Z1969,(R Z5492 u106 106),Z1969,Z1969⟩,⟨Z2791,Z6406,Z2791,Z2791⟩⟩,⟨⟨(R u79 Z341 79),Z3739,(R Z7365 u83 83),(R u79 Z341 79)⟩,⟨(R u82 Z1322 82),Z4859,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2209,Z5613,Z2209,Z2209⟩,⟨(R u62 Z2984 62),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u12 Z567 12),Z3992,(R Z7641 u92 92),(R u12 Z567 12)⟩,⟨(R u62 Z1518 62),(R Z5145 u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2347,Z5756,Z2347,Z2347⟩,⟨(R u62 Z3185 62),(R (R Z6823 u68 68) u92 92),(R u62 Z3185 62),(R u62 Z3185 62)⟩⟩,⟨⟨Z719,(R Z4377 u96 96),Z7732,Z719⟩,⟨Z1817,(R (R Z5371 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2530 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6927 u83 83),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3619,Z7132,(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),Z4754,(R Z7850 u116 116),(R Z1100 u24 24)⟩,⟨Z2016,(R Z5533 u96 96),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z6472 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3793,(R (R (R Z7427 u40 40) u92 92) u104 104),Z406⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4887 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2242,(R Z5654 u96 96),Z2242,Z2242⟩,⟨(R u63 Z3031 63),Z6688,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4127 u86 86),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u15 Z620 15)⟩,⟨Z1629,(R Z5173 u106 106),Z1629,Z1629⟩,⟨(R u62 Z2364 62),Z5781,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 Z3234 63),(R Z6843 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4460,(R (R Z7753 u40 40) u104 104),(R u15 Z739 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5391 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6068,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3413,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z262,Z3663,(R (R Z7157 u40 40) u104 104),Z262⟩,⟨Z1257,(R Z4795 u86 86),Z1257,Z1257⟩,⟨Z2125,Z5555,Z2125,Z2125⟩,⟨(R (R Z2883 u24 24) u40 40),Z6532,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3832,(R (R Z7473 u40 40) u104 104),Z455⟩,⟨Z1470,(R Z5083 u86 86),Z1470,Z1470⟩,⟨Z2259,(R Z5709 u96 96),Z2259,Z2259⟩,⟨Z3085,(R (R Z6728 u68 68) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z669,(R Z4256 u86 86),(R Z7687 u92 92),Z669⟩,⟨Z1735,(R Z5331 u86 86),Z1735,Z1735⟩,⟨Z2401,Z5828,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z4528 u96 96) u106 106),(R (R Z7777 u40 40) u104 104),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1900,(R Z5420 u96 96),Z1900,Z1900⟩,⟨(R Z2669 u20 20),Z6130,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,(R (R Z6994 u40 40) u104 104),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39053 ok39053)
