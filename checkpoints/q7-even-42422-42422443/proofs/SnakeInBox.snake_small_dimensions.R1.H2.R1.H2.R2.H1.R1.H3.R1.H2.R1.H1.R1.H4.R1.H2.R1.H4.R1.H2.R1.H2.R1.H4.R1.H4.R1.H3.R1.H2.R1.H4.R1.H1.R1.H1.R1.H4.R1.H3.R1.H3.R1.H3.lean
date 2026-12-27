import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s34271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 1044916484659019796) (lf 57349)) (node (lf 6509830173) (lf 900805697044971536) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 1116994970222805032) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1004413777510744084) (lf 16040911055) (lf 16040911055))) (node (node (lf 22541666230281) (lf 3359103) (lf 1098969576328593446) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 8855364976076177129488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2040023) (lf 138552156323884) (lf 2040023) (lf 2040023)) (node (lf 16577880279) (lf 1004413779524010034) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187983) (lf 13422100515) (lf 1044950569519480914) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 927851484602286104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1080976072969682998) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 1099000918718709842) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598996) (lf 109964250529850) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13758931077) (lf 1135017067730141212) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 8265123242996786741326) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 7453367386077380771848) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204359) (lf 3539297) (lf 8560054952304818077732) (lf 1204359)) (node (lf 55528894341157) (lf 1080943082922639376) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 963883575726948392) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 1004410480049553444) (lf 8255348851) (lf 8255348851))) (node (node (lf 1138699) (lf 927848735286345744) (lf 7453376411968333201450) (lf 1138699)) (node (lf 11745419407) (lf 6641530511643681980440) (lf 11745419407) (lf 11745419407)) (node (lf 67626206978131) (lf 1135043453861691436) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712114409) (lf 14966161464) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 102265520603180) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 8855419023669752184856) (lf 66524279136281) (lf 66524279136281)) (node (lf 843811) (lf 117661436018774) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 666607515399782408) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 136352865214584) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 8855419025868775440412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 9150666044325327929434) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 1098953083654602760) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122437) (lf 3244397) (lf 90167201693732) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 9297942718657935556624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832787653) (lf 1117024657037197352) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 1004400584578973734) (lf 2007157) (lf 2007157))) (node (node (lf 10537279627) (lf 112161126023192) (lf 9002956961756329164850) (lf 10537279627)) (node (lf 92487031319405306755432466) (lf 1008889885857480728) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 9150422829054728552500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 122608700719172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 112161864310830) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 963856087935942684) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 1008926176720978010) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 8117306057544056471560) (lf 3277077) (lf 3277077))) (node (node (lf 1279072873855819796) (lf 1008923975214694486) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1663051) (lf 123151745122344) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1004393985495842824) (lf 7449960491) (lf 7449960491)) (node (lf 3162439) (lf 7453250299084138692628) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 1044925280752042020) (lf 4764917767)) (node (lf 31338833158153) (lf 8855274904083629555728) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761367) (lf 1008906378532012076) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 882798991828877354) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723147) (lf 112163273539612) (lf 1044956066809086008) (lf 5301723147)) (node (lf 64325255864357) (lf 900818891721572376) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353243) (lf 8855401024664405458996) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887))) (node (node (lf 14429659287) (lf 1080971125033140276) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 8855220867485170778140) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 981902380201885782) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 7748398197666958622728) (lf 3408159) (lf 3408159))) (node (node (lf 516123) (lf 684626311150501904) (lf 516123) (lf 516123)) (node (lf 8043708269824413548682) (lf 1116991671687872552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788191944845590572) (lf 74774039224328) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293521) (lf 1098959680723943444) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548869) (lf 3195229) (lf 747687701855387684) (lf 548869)) (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 119860189937704) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 990873288258060308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9740061028098481635332) (lf 3506559) (lf 801734195918815274) (lf 9740061028098481635332)) (node (lf 164929764409380) (lf 8855401004873196158992) (lf 164929764409380) (lf 164929764409380)) (node (lf 14430052505) (lf 1135020364117164076) (lf 14430052505) (lf 14430052505)) (node (lf 16577650871) (lf 122607492759602) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 113260637044776) (lf 1099005860212736104) (lf 1812111379)) (node (lf 135801968418967) (lf 1135017067461705752) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 1008916280176803898) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 120953527591004) (lf 8658034785) (lf 8658034785))) (node (node (lf 84122774184073) (lf 1135009371618508858) (lf 84122774184073) (lf 84122774184073)) (node (lf 56630687883271) (lf 1008918477186793500) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 9298167932724164952142) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 8117459179931387346952) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3309923) (lf 7231925407792333471780) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 819734300642869264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12470404365078690807826) (lf 1117005965339246632) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332435) (lf 945846088077295652) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033385995) (lf 1080953530431176720) (lf 8117513241818613563434) (lf 5033385995)) (node (lf 131403384971407) (lf 8264843990133075312664) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357961242) (lf 1008916279371497518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1004411581708681284) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 119859854393388) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 9150593950447406153752) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 136353133691000) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8117233999950018412552) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 123158994116704) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 9298167905236374257692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 9298240000213807661152) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440955) (lf 738671706507608084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3211631) (lf 882795694166409252) (lf 1220741)) (node (lf 127005875298439) (lf 7600869285471334072336) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443400341) (lf 1135002771930857516) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 1004410480183771174) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13758505093) (lf 1116999920173121560) (lf 945863679390810168) (lf 13758505093)) (node (lf 8929061901273753084066) (lf 810731499300421656) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 1080973873812209716) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 1004413780866187334) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147957909) (lf 981880387217866798) (lf 12147957909) (lf 12147957909)) (node (lf 2072763) (lf 1116978477548240924) (lf 2072763) (lf 2072763)) (node (lf 7315726437) (lf 1080987069293920352) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 6272640657369000624136) (lf 3408153) (lf 3408153))) (node (node (lf 14832345243) (lf 1117012567442522202) (lf 14832345243) (lf 14832345243)) (node (lf 12175328513094792527882) (lf 819750793317302312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 882780300131205128) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 7231925398996240449556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 3473785) (lf 7453250308979743342630) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 981894679593959440) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12618104422856248672278) (lf 13691846700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 945849386612178986) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 1099005860212703288) (lf 9731956871)) (node (lf 11363716797751741415444) (lf 8264952076524132401176) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101305037) (lf 8855446060660679245876) (lf 15101305037) (lf 15101305037)) (node (lf 1007711) (lf 1044957722653294666) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 8264952078723155656732) (lf 1630403) (lf 1630403)) (node (lf 1099005867796758692) (lf 1008926176989413466) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178789) (lf 801715504221143048) (lf 3178789) (lf 3178789))) (node (node (lf 516111) (lf 918817896531165200) (lf 516111) (lf 516111)) (node (lf 13758980293) (lf 112162400288808) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 738671709124853780) (lf 7584211047) (lf 7584211047)) (node (lf 3227987) (lf 9002893894868871446548) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 8117315080136474017828) (lf 155659)) (node (lf 1351843) (lf 79167790317584) (lf 1351843) (lf 1351843)) (node (lf 6510206993) (lf 138551887888424) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 122605479493652) (lf 7584194665) (lf 7584194665))) (node (node (lf 84122371432581) (lf 138551552344099) (lf 891806189405798442) (lf 84122371432581)) (node (lf 61026049777679) (lf 8855446040869469945872) (lf 61026049777679) (lf 61026049777679)) (node (lf 2040009) (lf 1008926169741606956) (lf 2040009) (lf 2040009)) (node (lf 13872528070710259515496) (lf 111055640977464) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570453523) (lf 131954482479144) (lf 5570453523) (lf 5570453523)) (node (lf 135252212596886) (lf 1080976070956417048) (lf 135252212596886) (lf 135252212596886)) (node (lf 12987084341976450695200) (lf 8855364999165921312826) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 127558314983528) (lf 3195139) (lf 3195139))) (node (node (lf 84122707067016) (lf 113263120072739) (lf 84122707067016) (lf 84122707067016)) (node (lf 12027736550504384708614) (lf 7896134290838605381660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 8265123247394833252438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440943) (lf 9002920909869565952008) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 801730900873592868) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 963849490866208784) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134419) (lf 1135024762163740712) (lf 14430134419) (lf 14430134419)) (node (lf 16846332147) (lf 1044925280483532836) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 89620398538776) (lf 990889780730855474) (lf 1269899)) (node (lf 1974447) (lf 83565836828696) (lf 1974447) (lf 1974447)) (node (lf 121510733373595) (lf 1080976072432812078) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 945863680263340100) (lf 16980599019) (lf 16980599019))) (node (node (lf 29138736029701) (lf 131952334995500) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104751532957909018) (lf 9298275989428408090648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 1008919579651211342) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 6125057697579801018376) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 138552156323875) (lf 1286173) (lf 1286173)) (node (lf 15638012103) (lf 98959536521256) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 14965792824) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 9002902910864219226148) (lf 13221666949)) (node (lf 1035927981061849222) (lf 8855247882485865283600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007237) (lf 927840484519739436) (lf 2007237) (lf 2007237)) (node (lf 13724936103172250681396) (lf 1004423674323501094) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 918820095555354756) (lf 89620667007004) (lf 1098986069003108408) (lf 918820095555354756)) (node (lf 1482805) (lf 927825091356885016) (lf 1482805) (lf 1482805)) (node (lf 1567320846489067610) (lf 1008918478797406260) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020102025499227619436) (lf 1004423676470984774) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6641530511650192507012) (lf 1080959579020197934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2072757) (lf 112160655376412) (lf 2072757) (lf 2072757)) (node (lf 7852630117) (lf 1135039060915486832) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 8117315064743311228936) (lf 3522841) (lf 3522841))) (node (node (lf 1810589) (lf 1117015865977405536) (lf 1810589) (lf 1810589)) (node (lf 129206509478091) (lf 1116988373152940072) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930667) (lf 909801897895477256) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 9002812830075578630164) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 7231925408891845099558) (lf 11208417415)) (node (lf 25841543503883) (lf 1135017066924834832) (lf 25841543503883) (lf 25841543503883)) (node (lf 14430134423) (lf 131954818023468) (lf 14430134423) (lf 14430134423)) (node (lf 8121147495) (lf 1044928579018416170) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 1044942872938086468) (lf 13892706443)) (node (lf 134702322573477) (lf 900819991233216536) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709890863261) (lf 900822192269770806) (lf 123709890863261) (lf 123709890863261)) (node (lf 115457138689183988937637950) (lf 1099000918181838922) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 109964250497078) (lf 13745439023113) (lf 13745439023113)) (node (lf 178127595151426) (lf 8264961085922410414108) (lf 178127595151426) (lf 178127595151426)) (node (lf 7047274567) (lf 1080987069562355808) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 882780298319167496) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 8264825971336519286800) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 1116992771199516712) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 1004396185324437524) (lf 7449960495) (lf 7449960495)) (node (lf 3359063) (lf 8117477200926966628372) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 6567806592340562624548) (lf 1204357)) (node (lf 1351717) (lf 112159850037264) (lf 1351717) (lf 1351717)) (node (lf 184724396556304) (lf 123158993305640) (lf 184724396556304) (lf 184724396556304)) (node (lf 16175194345) (lf 1004396186398179364) (lf 16175194345) (lf 16175194345))) (node (node (lf 900799099506311300) (lf 837759150552727568) (lf 1044928579018096682) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 9298239956233342550032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711753881) (lf 1117015860944044076) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259417144) (lf 120952655151160) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013707411) (lf 95668450738220) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8855364980474223640600) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 9150593969139103825978) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 134155384815724) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 123158725681248) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 9150512887853136592924) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040680) (lf 9298167937122211463254) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 8560280116893024223240) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 909817289648832548) (lf 4630585349)) (node (lf 30239724216359) (lf 1134986279256424464) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810643) (lf 1135026961187029032) (lf 1810643) (lf 1810643)) (node (lf 16577880243) (lf 122606553235492) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 810737553325326360) (lf 8117450195821876772914) (lf 13624270987)) (node (lf 1466419) (lf 112160386908184) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 9298276001523035996206) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 1044942872669577284) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931263069331460) (lf 138551552344108) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16845856947) (lf 837755296490520604) (lf 16845856947) (lf 16845856947)) (node (lf 1892515) (lf 981902379933450326) (lf 1892515) (lf 1892515)) (node (lf 3424531) (lf 7231862342004387381256) (lf 3424531) (lf 3424531))) (node (node (lf 10478164982626875818004) (lf 1080977167783411747) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490495625) (lf 13690568744) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 134155384815679) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 8117315071340380995604) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3195253) (lf 945846088949710884) (lf 2617319431)) (node (lf 57727112241189) (lf 900822189719633936) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672917) (lf 1080962874132037676) (lf 14832672917) (lf 14832672917)) (node (lf 16712114419) (lf 1098969576328912934) (lf 16712114419) (lf 16712114419))) (node (node (lf 112160656195716) (lf 878300893853155356) (lf 111057922768952) (lf 112160656195716)) (node (lf 29140480991253) (lf 1116976278525018136) (lf 29140480991253) (lf 29140480991253)) (node (lf 1567320846489067548) (lf 8265069185507607035956) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980599029) (lf 122608834936902) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838921751) (lf 819754099167117364) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 1008892084880769052) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1008919579919646798) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 765686707202113544) (lf 3473693) (lf 3473693))) (node (node (lf 516129) (lf 1135039060579942512) (lf 516129) (lf 516129)) (node (lf 129207314800843) (lf 927840484519739432) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 990866691188293640) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178833) (lf 945837291111645204) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 3441021) (lf 945847186716295206) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1008918476381487120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116066455) (lf 119860458373164) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 122607492333618) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842263877932630150) (lf 107214463729704) (lf 8117513259410799607882) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 918836588765986840) (lf 134702322458773) (lf 134702322458773)) (node (lf 9298167940976811278492) (lf 1080973873946427446) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023663) (lf 1044957723190165586) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188949) (lf 1080963977066709046) (lf 31338296188949) (lf 31338296188949)) (node (lf 1459221259480481796) (lf 927851484870721564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1135039061183922288) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 990866690986672136) (lf 3326247) (lf 3326247))) (node (node (lf 1826959) (lf 702640709660016656) (lf 1826959) (lf 1826959)) (node (lf 7449731143) (lf 927843783054671912) (lf 7449731143) (lf 7449731143)) (node (lf 16175194343) (lf 882786897200971796) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 9002956945263654748180) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 9003056024455457079316) (lf 90117)) (node (lf 2214797329) (lf 918820095554453520) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 13691846696) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 945837291984273428) (lf 16040714415) (lf 16040714415))) (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 7453367402570055188518) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 9150512881256066826256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761433) (lf 1008919572671741996) (lf 1761433) (lf 1761433)) (node (lf 16577880247) (lf 1004418177570586674) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 13423108136) (lf 1098993765584830546) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 1008916277895102488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 9298276005921082507318) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 1044956066809110620) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428896601853558792) (lf 112163273785402) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412634141899923931268) (lf 927853683893977116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 8855419053356566134862) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 7748515291257270468616) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3162467) (lf 765702103854563364) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 1116971880478474256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 63228026216531) (lf 981897974504865832) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 1004411579561197604) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885804043) (lf 1008885487810928656) (lf 8560199070791429079082) (lf 2885804043)) (node (lf 16040452263) (lf 918820096091324440) (lf 16040452263) (lf 16040452263)) (node (lf 51133398278171) (lf 8264952088618760306734) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905708437736) (lf 134148203995192) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161240211) (lf 13691805740) (lf 14161240211) (lf 14161240211)) (node (lf 31339638497305) (lf 9150566928849641881624) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 119860459274330) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 138551888470140) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 9150566931048665137180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 9298239996915272777818) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 6125057704176870785044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3260781) (lf 1098968476816965668) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 6862999522521609830416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443482323) (lf 1135039055815114792) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867123) (lf 91263693422630) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13758505099) (lf 112163273506840) (lf 9003001997752602951730) (lf 13758505099)) (node (lf 100617462112403) (lf 1080947480969150488) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 112163609280564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1098986069003329604) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 112163273687086) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 981870486713860124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990819) (lf 1080983770759037018) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 8560027915313891016712) (lf 3293461) (lf 3293461))) (node (node (lf 10537361557) (lf 1008923977362178134) (lf 10537361557) (lf 10537361557)) (node (lf 50033081278475) (lf 131948911886376) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 1004396184519131144) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 8117333085738890510356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 9003056033251550101540) (lf 4765048839)) (node (lf 57728185999397) (lf 9297996761853464100880) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426781003847) (lf 1080963973643681836) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 1004411579963850794) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723143) (lf 927848736091652124) (lf 120953527566392) (lf 5301723143)) (node (lf 64325255864341) (lf 918833290231054360) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832853149) (lf 9150548929844295155764) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 990902975072010314) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 1116991671687872547) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 918833290499489820) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1008923977966157910) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 8117333079141820743688) (lf 3440927) (lf 3440927))) (node (node (lf 778267) (lf 6641512492847125954576) (lf 778267) (lf 778267)) (node (lf 8634004080183119200394) (lf 1135006070465789992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314358828) (lf 122604674187272) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342673) (lf 7453367392674450538516) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 7231871364596804927524) (lf 90119)) (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 123158724870184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211053) (lf 1004423673115541524) (lf 7584211053) (lf 7584211053))) (node (node (lf 9740061028098951421958) (lf 3539327) (lf 7453286339975785627690) (lf 9740061028098951421958)) (node (lf 1351139264859291684) (lf 9298122862643030704144) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1843401) (lf 981902372551442476) (lf 1843401) (lf 1843401)) (node (lf 9150697582724241866934) (lf 1099000916571226162) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 119859854393384) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 927853683625541656) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 1080973874214862906) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 122610311331932) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268893333) (lf 1135014320964337722) (lf 10268893333) (lf 10268893333)) (node (lf 12027736550504854511682) (lf 1080976071224852508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 9150666037728258162766) (lf 16577781927) (lf 16577781927)) (node (lf 3522861) (lf 7748542312855034740744) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3342691) (lf 7305712384087305895972) (lf 1597579)) (node (lf 125906229436549) (lf 109960826814480) (lf 125906229436549) (lf 125906229436549)) (node (lf 12470512451469747699730) (lf 1135020364117164072) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332403) (lf 1004418176631062564) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 1080971122617221136) (lf 8560280135584721895466) (lf 5033517067)) (node (lf 131403384938639) (lf 8855139800492854706200) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 1080973873409556526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 909834881834975295) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496403) (lf 123156241842220) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 9298167903037351002136) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 138552156946556) (lf 1925349) (lf 1925349)) (node (lf 3358987) (lf 8559955857719852957704) (lf 3358987) (lf 3358987))) (node (node (lf 14698111115) (lf 131955086876784) (lf 14698111115) (lf 14698111115)) (node (lf 13490512069) (lf 9150666010240467468316) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 9298276029010826690656) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473723) (lf 7231862348601457147924) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3285391) (lf 9002893903664964468772) (lf 1351813)) (node (lf 819750800901554310) (lf 7896017190651223769104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810629) (lf 819754091852234796) (lf 1810629) (lf 1810629)) (node (lf 68727597867061) (lf 1004411579695415334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758603409) (lf 1135014318682636312) (lf 990899676335603768) (lf 13758603409)) (node (lf 8929043885775664726162) (lf 819738698689380376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 1117002670831239220) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558109) (lf 945864779774967878) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537312389) (lf 981891932828155950) (lf 10537312389) (lf 10537312389)) (node (lf 12550840477) (lf 1134992876326158364) (lf 12550840477) (lf 12550840477)) (node (lf 7852597349) (lf 1117015866312949856) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 747672308692598792) (lf 3424537) (lf 3424537))) (node (node (lf 14832345243) (lf 1135026965952036954) (lf 14832345243) (lf 14832345243)) (node (lf 12175328519691862294538) (lf 927837185984806952) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1004410478170505224) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 7305712375291212873748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 8117333095634495160358) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 1008916277358231568) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12618104422856248573974) (lf 113263120072748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 1004418177033715754) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745239183) (lf 1080971123422527516) (lf 134148204101688) (lf 11745239183)) (node (lf 12148170917) (lf 8855247886883911794712) (lf 12148170917) (lf 12148170917)) (node (lf 16980386013) (lf 9150593965840568942644) (lf 16980386013) (lf 16980386013)) (node (lf 974959) (lf 111057922941002) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 1135014320561684532) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 8855247889082935050268) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1080983771027472474) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 7231925392399170682888) (lf 3195173) (lf 3195173))) (node (node (lf 778255) (lf 7600743184681767469072) (lf 778255) (lf 778255)) (node (lf 14832738507) (lf 927841584031383592) (lf 14832738507) (lf 14832738507)) (node (lf 7584211023) (lf 1004392886789505044) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 8117459186528457113620) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 810727101253877776) (lf 1368227) (lf 1368227)) (node (lf 7583948817) (lf 113263388508200) (lf 7583948817) (lf 7583948817)) (node (lf 8657969261) (lf 1098959680724262932) (lf 8657969261) (lf 8657969261))) (node (node (lf 110511187435657) (lf 89619861667856) (lf 909820588183715882) (lf 110511187435657)) (node (lf 11142112669538808283150) (lf 9150593946049359642640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1646745) (lf 1080983764853276716) (lf 1646745) (lf 1646745)) (node (lf 113643749955258445950943288) (lf 122609103093816) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82814444134824463330082835) (lf 136350381572136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135252212498582) (lf 1117004867975446552) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101313244) (lf 9150512904345811009594) (lf 15101313244) (lf 15101313244)) (node (lf 3219847) (lf 1099005860212703327) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 113263121031246) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 8043708243428550230044) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 8855419057754612645974) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 8117513223126915891208) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3178857) (lf 9002812838871671652388) (lf 1089541)) (node (lf 1026919682161262724) (lf 1008885487811002384) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16309248211) (lf 1008926169741606952) (lf 16309248211) (lf 16309248211)) (node (lf 16443662547) (lf 1044957720103157796) (lf 16443662547) (lf 16443662547))) (node (node (lf 1400971) (lf 89620398571544) (lf 1044932977064607794) (lf 1400971)) (node (lf 16174669969) (lf 810731499300388888) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139035) (lf 9150512897748741242926) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931263069331474) (lf 136350381572140) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11585104751532957843482) (lf 85764860084252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 1080977173689270350) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 6272631650169745866760) (lf 3457297) (lf 3457297))) (node (node (lf 51129237069845) (lf 138552156905596) (lf 51129237069845) (lf 51129237069845)) (node (lf 13490512009) (lf 100059182366760) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465800) (lf 122608834625599) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3547567) (lf 738671709997269012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8117477209723059650596) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 9150395787665754980368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613973) (lf 963869282075574316) (lf 1613973) (lf 1613973)) (node (lf 13724918087124272316468) (lf 1044957720237375526) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 112159850840196) (lf 107212853051420) (lf 990900775847247928) (lf 112159850840196)) (node (lf 31339638579237) (lf 981868287690637336) (lf 31339638579237) (lf 31339638579237)) (node (lf 1567305453124927516) (lf 1080976072835465268) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 14020102025499227619420) (lf 1044943972181205062) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 2072733) (lf 927827290380140572) (lf 2072733) (lf 2072733)) (node (lf 7315693637) (lf 1135043458961997944) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 8560036922513145774088) (lf 3375389) (lf 3375389))) (node (node (lf 270363) (lf 1135030262339436640) (lf 270363) (lf 270363)) (node (lf 113813212455051) (lf 819754091852234792) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722712109) (lf 1004413776705437704) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260747) (lf 882786895388934164) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 9002812839971183280166) (lf 13355901063)) (node (lf 58827026571307) (lf 927853683088670736) (lf 58827026571307) (lf 58827026571307)) (node (lf 16577650887) (lf 136352864600108) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 1044957720505810986) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 10939105320) (lf 9003056050843736145988) (lf 11745222791)) (node (lf 134702322573461) (lf 918834389742698520) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353229) (lf 112163609296950) (lf 16980353229) (lf 16980353229)) (node (lf 2056439) (lf 990907373118521426) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301653) (lf 112163273752630) (lf 31337759301653) (lf 31337759301653)) (node (lf 178125514752004) (lf 8855256896282189807644) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047274535) (lf 1117015866581385312) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 891787497708126216) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 8855121781696298680336) (lf 1826971) (lf 1826971)) (node (lf 5302214727) (lf 1135007169977434152) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 1004400583371014164) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 9002920916466635718676) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 765702100364902436) (lf 1335429)) (node (lf 29140078370853) (lf 927820693310341136) (lf 29140078370853) (lf 29140078370853)) (node (lf 184725470298128) (lf 131955086458920) (lf 184725470298128) (lf 184725470298128)) (node (lf 16175186152) (lf 1004400584444756004) (lf 16175186152) (lf 16175186152))) (node (node (lf 900803497552822404) (lf 109964250185744) (lf 93465736577066) (lf 900803497552822404)) (node (lf 11745452199) (lf 9298275985030361579536) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867253129368) (lf 1135030259721961516) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710125199416) (lf 122610311200824) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161191059) (lf 98966985670700) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 9150512885654113337368) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 9298239979323086733370) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 6051198663690790535176) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 131954818023459) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 9298086840443081441308) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 8855446081551400173658) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 990866692060708872) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 945846087204667428) (lf 2483200005)) (node (lf 25841275035655) (lf 6641611572038928285712) (lf 25841275035655) (lf 25841275035655)) (node (lf 1728709) (lf 1080987063388209192) (lf 1728709) (lf 1728709)) (node (lf 16846315731) (lf 1098968476817285156) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 878300893584719896) (lf 9002893911361545863218) (lf 11476885643)) (node (lf 32439284441139) (lf 927825091356852248) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 900819993112264756) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 1044957722250641476) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657363) (lf 810743601377476654) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550758555) (lf 109961632088092) (lf 12550758555) (lf 12550758555)) (node (lf 1990891) (lf 1008923977697722454) (lf 1990891) (lf 1990891)) (node (lf 3490067) (lf 7305649318299359805448) (lf 3490067) (lf 3490067))) (node (node (lf 10478164982626875818004) (lf 1080977171206242382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128106595131529) (lf 113254932512808) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 1004384089891045384) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 9002758786880050085908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 8560280132286187012132) (lf 4764803079)) (node (lf 31338833174537) (lf 918836588229115920) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443482261) (lf 1116991671687872556) (lf 16443482261) (lf 16443482261)) (node (lf 136905641320629) (lf 1099000915765919782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 878301993364799516) (lf 1098989367538040888) (lf 1171471)) (node (lf 64324987412517) (lf 918829991696121880) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101305051) (lf 8855364995867386429492) (lf 15101305051) (lf 15101305051)) (node (lf 16980599005) (lf 1098987168514957382) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268893331) (lf 837768497676632116) (lf 10268893331) (lf 10268893331)) (node (lf 516143) (lf 1080949679992438812) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1080977173957705806) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 7231889363602151653384) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 981883680853491752) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1004423672310235144) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211601) (lf 990873288056438804) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541129293831) (lf 3473789) (lf 990883183661088806) (lf 22541129293831)) (node (lf 102816082649227) (lf 1080976070419546128) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 123158993305644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 882803389875388466) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 100066497314856) (lf 990902975944425546) (lf 1187857)) (node (lf 1098977826827436180) (lf 8264979098121896673304) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 1117002670965456950) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 115455969452114) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 1116992774085738550) (lf 31337759285257) (lf 31337759285257)) (node (lf 13758963909) (lf 981894680399265820) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118569510) (lf 1135043459230433400) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457321) (lf 1044909887320424456) (lf 3457321) (lf 3457321))) (node (node (lf 122056126677134) (lf 6420169578360718196752) (lf 122056126677134) (lf 122056126677134)) (node (lf 5302181903) (lf 981886979388424232) (lf 5302181903) (lf 5302181903)) (node (lf 16175194319) (lf 1004410478975811604) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 8560280123490093989908) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 1098959680724369428) (lf 155653)) (node (lf 6509830169) (lf 7600761199080276983824) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998051014) (lf 113263120072744) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 1004418175557320724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9739988966106397196292) (lf 3408255) (lf 8560280133385698639910) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 9298086833846011674640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101255881) (lf 1080977167783411756) (lf 15101255881) (lf 15101255881)) (node (lf 16577781975) (lf 1004423675128807474) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 13423370280) (lf 1044956067077619804) (lf 1187977)) (node (lf 100617327796375) (lf 1080973871933161496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 112163609329722) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 1044957723861254236) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330428900450345598984) (lf 981891933633462330) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630279) (lf 963882480913006620) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9150566958536455831630) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 8560172030501967134728) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3228003) (lf 9002776810074652622884) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1134986279256391696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033618214931) (lf 1008919572671741992) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 909817291058266148) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033287691) (lf 1008895936393117712) (lf 909820590465564714) (lf 5033287691)) (node (lf 16040452239) (lf 7600761203478323494936) (lf 16040452239) (lf 16040452239)) (node (lf 50033349713947) (lf 9150395804158429397038) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 134155384815672) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 117658683621420) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 9298140881439586730008) (lf 66524279119913) (lf 66524279119913)) (node (lf 876579) (lf 123158994157664) (lf 876579) (lf 876579)) (node (lf 3260681) (lf 7305577260705321746440) (lf 3260681) (lf 3260681))) (node (node (lf 14698127515) (lf 117661435977814) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 8855446047466539712540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 9298276025712291807322) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 6272631656766815633428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 8117450188125295378468) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 900818891184701456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832787605) (lf 1135043453861691432) (lf 14832787605) (lf 14832787605)) (node (lf 66528306159669) (lf 122606687027238) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13758603403) (lf 1008913529116033048) (lf 9003056040948131495986) (lf 13758603403)) (node (lf 102816619585683) (lf 1116976278524985368) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 927851486481334324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1099000917779185732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537345173) (lf 927837191689322542) (lf 10537345173) (lf 10537345173)) (node (lf 1532085) (lf 1008892084880736284) (lf 1532085) (lf 1532085)) (node (lf 8929278100447367282850) (lf 1117012567778066522) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 738665112927502344) (lf 3326229) (lf 3326229))) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519692063694914) (lf 136347495268392) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1004400582565707784) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 9002776801278559600660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 1098968476817391652) (lf 9597689991)) (node (lf 57727112224777) (lf 112163608985616) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834326425623) (lf 1116992771199516716) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 909820589593149482) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 1098999263142838328) (lf 5301985295)) (node (lf 64324987297813) (lf 7600869289869380583448) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766861) (lf 8265123228703135580212) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 1004423676739420234) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 1116991674574110772) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 7600869292068403839004) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1080981572004216918) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 8560054936911655288840) (lf 3490079) (lf 3490079))) (node (node (lf 516119) (lf 6862873421732043227152) (lf 516119) (lf 516119)) (node (lf 8634058123378647646346) (lf 837769590141796392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1098953083654496264) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 8117450179329202356244) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 7305658340891777351716) (lf 155655)) (node (lf 352291) (lf 9150287701274697891856) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 131954818023464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 1044957719029415956) (lf 7584211049) (lf 7584211049))) (node (node (lf 9740061028098951421956) (lf 107212852977692) (lf 9002812842170206535722) (lf 9740061028098951421956)) (node (lf 1433647) (lf 9150566924451595370512) (lf 1433647) (lf 1433647)) (node (lf 2040033) (lf 1080981565829988396) (lf 2040033) (lf 2040033)) (node (lf 2039929) (lf 122608700391480) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 123156241842216) (lf 5570207763) (lf 5570207763)) (node (lf 100617260679318) (lf 981896879154085912) (lf 100617260679318) (lf 100617260679318)) (node (lf 1843297) (lf 1008918479200059450) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1099000919389798492) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 13691846819) (lf 10268893321) (lf 10268893321)) (node (lf 12027664488512300269574) (lf 1117004868243882012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 9298239990318203011150) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 8117477194329896861704) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3424615) (lf 8117369123332002562084) (lf 1335443)) (node (lf 98967120789636) (lf 112159850070032) (lf 98967120789636) (lf 98967120789636)) (node (lf 12470512453668770955282) (lf 981902372551442472) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 990882084351082532) (lf 7718199347) (lf 7718199347))) (node (node (lf 9814001136677396004875) (lf 1135014318145765392) (lf 990885383758381098) (lf 9814001136677396004875)) (node (lf 1071952929991475342) (lf 9150287705672744402968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439179) (lf 1135017068938100782) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 909834883244310596) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496389) (lf 123158389325868) (lf 15944596496389) (lf 15944596496389)) (node (lf 11584834533905444192282) (lf 9150666008041444212760) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 963883583377424462) (lf 1990885) (lf 1990885)) (node (lf 3440907) (lf 666607518889443336) (lf 3440907) (lf 3440907))) (node (node (lf 14698373275) (lf 131955087138928) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147973) (lf 9298239962830412316700) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465828) (lf 9298276037806919712880) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 7305649324896429572116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3375473) (lf 8117459195324550135844) (lf 1613957)) (node (lf 1035927981531652258) (lf 8043591143241168617488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2007261) (lf 109963242799148) (lf 2007261) (lf 2007261)) (node (lf 66528306044981) (lf 1004413778718703654) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13758603397) (lf 89620666974236) (lf 1044942872669356088) (lf 13758603397)) (node (lf 8929061900174174208146) (lf 109961363685400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 927853685504589876) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 1004418178912763974) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12147990677) (lf 1008901984982138926) (lf 12147990677) (lf 12147990677)) (node (lf 16980074653) (lf 783712100156801052) (lf 16980074653) (lf 16980074653)) (node (lf 7047258181) (lf 1135030264822464608) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 7231871349203642138632) (lf 3473689) (lf 3473689))) (node (node (lf 1286293) (lf 1080987066810892384) (lf 1286293) (lf 1286293)) (node (lf 99740291233317385788735498) (lf 1008901980485435432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 891787499385962504) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 8560090972305744085012) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 8560054953404329705510) (lf 11208351879)) (node (lf 1400875) (lf 1080973871396290576) (lf 1400875) (lf 1400875)) (node (lf 103367511432038389123694614) (lf 119860189937708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618513076) (lf 990885382885965866) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892722831) (lf 1116999920441557020) (lf 990899677409542212) (lf 13892722831)) (node (lf 12148170901) (lf 9150395792063801491480) (lf 12148170901) (lf 12148170901)) (node (lf 15101304989) (lf 9150666023434607001652) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 122609103372362) (lf 974943) (lf 974943))) (node (node (lf 7896026202252887867526) (lf 837769597188259894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 9150395794262824747036) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1117012568046501978) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 8117369107938839773192) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 7895891089861657165840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832738501) (lf 1008906378532012072) (lf 14832738501) (lf 14832738501)) (node (lf 7584210991) (lf 1004393986301149204) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 891794097328144404) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 747687705345048612) (lf 1106053)) (node (lf 1400995) (lf 819734300642836496) (lf 1400995) (lf 1400995)) (node (lf 7584096273) (lf 117661435084840) (lf 7584096273) (lf 7584096273)) (node (lf 8657969257) (lf 1099000914557960212) (lf 8657969257) (lf 8657969257))) (node (node (lf 684626317392527492) (lf 89619861700624) (lf 945849385739550762) (lf 684626317392527492)) (node (lf 11142328850567594852390) (lf 9298167898639304491024) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2039961) (lf 1135026961187029036) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515448) (lf 115454224359480) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 136352529055784) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 1135019266484961304) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843877) (lf 8855419042361449857082) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1099005867393450088) (lf 3252619) (lf 3252619))) (node (node (lf 1946378251) (lf 119860190797914) (lf 1946378251) (lf 1946378251)) (node (lf 127007486189767) (lf 8265069172313467502620) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 8855446079352376918102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 945830695786921992) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 882795691481956388) (lf 1409359877)) (node (lf 1026919682161262724) (lf 1080943082922672144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698569875) (lf 1080983764853276712) (lf 14698569875) (lf 14698569875)) (node (lf 16443662515) (lf 90167201751076) (lf 16443662515) (lf 16443662515))) (node (node (lf 1663115) (lf 107212584615960) (lf 97863783088178) (lf 1663115)) (node (lf 1974417) (lf 819738698689347608) (lf 1974417) (lf 1974417)) (node (lf 138003407855819) (lf 8265123225404600696878) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 990899676537126980) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836929063844724740) (lf 136352529055788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824107) (lf 783712100156768284) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 1117005970708299854) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 6567779555349635563528) (lf 3490065) (lf 3490065))) (node (node (lf 51129505521685) (lf 1008919577168183374) (lf 51129505521685) (lf 51129505521685)) (node (lf 128106595147913) (lf 102258474057768) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 122609103093823) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178821) (lf 9002749779680795328532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3506545) (lf 9002920925262728740900) (lf 1105927)) (node (lf 31338833174565) (lf 9297969740255699828752) (lf 31338833174565) (lf 31338833174565)) (node (lf 2007189) (lf 981883680853491756) (lf 2007189) (lf 2007189)) (node (lf 13724936101522781798452) (lf 91266713640998) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112160656195722) (lf 783715955829489692) (lf 1044943972181000248) (lf 112160656195722)) (node (lf 31339638579221) (lf 1008889885857513496) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839492374438441861148) (lf 1117004869854494772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227553884) (lf 1044957722384859206) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 3691192343) (lf 3691192343)) (node (lf 138550948823196) (lf 963856087935975452) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315693605) (lf 963883583645859918) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 747672312182259720) (lf 3391773) (lf 3391773))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 109963242799144) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792478765) (lf 945830694914506760) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293515) (lf 891794094777892884) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 882796790993584166) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 963882480107700240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14430036119) (lf 138551887888428) (lf 14430036119) (lf 14430036119)) (node (lf 8121147447) (lf 93465736896554) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 95668450738216) (lf 1098986069003436100) (lf 13892706439)) (node (lf 12148056213) (lf 9150404799263056248856) (lf 12148056213) (lf 12148056213)) (node (lf 14832738461) (lf 981894682144096310) (lf 14832738461) (lf 14832738461)) (node (lf 2056431) (lf 1004423677276291154) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 31337759301641) (lf 31337759301641)) (node (lf 1459221259480481796) (lf 8855274910680699322396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927751) (lf 1135030265090900064) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 909801896486043656) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 9150269686876188377104) (lf 1237135) (lf 1237135)) (node (lf 7449731147) (lf 109963645501480) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 81370236256276) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424599) (lf 8117513229723985657876) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7453250307880231714852) (lf 1597573)) (node (lf 24741763391493) (lf 981863889644093456) (lf 24741763391493) (lf 24741763391493)) (node (lf 1513271053890732048) (lf 136353133035560) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1990771) (lf 122606552809508) (lf 1990771) (lf 1990771))) (node (node (lf 900803498022609030) (lf 112163273441296) (lf 1098971775351849002) (lf 900803498022609030)) (node (lf 11745452175) (lf 702645107438092312) (lf 11745452175) (lf 11745452175)) (node (lf 1794139) (lf 1117024657037197356) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 127558314950712) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 107214463729708) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 9298086838244058185752) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 9298276008120105762874) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 6124985639985762959368) (lf 3326211) (lf 3326211))) (node (node (lf 3959644171) (lf 131954818441328) (lf 3959644171) (lf 3959644171)) (node (lf 118211393151111) (lf 8265105201110486532124) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 9150593986731289870426) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391797) (lf 9003001974662858768392) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 990882084149461028) (lf 4630683653)) (node (lf 56628003282983) (lf 900815592649768976) (lf 56628003282983) (lf 56628003282983)) (node (lf 2007251) (lf 1117015860944044072) (lf 2007251) (lf 2007251)) (node (lf 16846315699) (lf 1099000915631702052) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 819744752580083736) (lf 9002902918560800620594) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 963853888912687128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029675210) (lf 918834391621746740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 107759387836479) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845856939) (lf 112160655343644) (lf 16845856939) (lf 16845856939)) (node (lf 1925315) (lf 1080981571735781462) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 7453223270889304653832) (lf 3178773) (lf 3178773))) (node (node (lf 1279072873855819802) (lf 1135020368882270286) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 15638012041) (lf 117653515894824) (lf 15638012041) (lf 15638012041)) (node (lf 7315742763) (lf 738665112055087112) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 6567806583544469602324) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 990882085223497764) (lf 2617368583)) (node (lf 57728185999399) (lf 7600896307069098344464) (lf 57728185999399) (lf 57728185999399)) (node (lf 16443285653) (lf 109963377033260) (lf 16443285653) (lf 16443285653)) (node (lf 16980549875) (lf 1004400584847409194) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 878304192388087836) (lf 1044950569250865208) (lf 3154255887)) (node (lf 64324987412501) (lf 8264925054926368129048) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890977997) (lf 9150512901047276126260) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105000128732) (lf 1099000917913403462) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10268893319) (lf 112163273736244) (lf 10268893319) (lf 10268893319)) (node (lf 1597507) (lf 1116978477548273692) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1117005970976735310) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 7305676339897124077576) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 5756068777307456864272) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 1008905279020367912) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148749317144620) (lf 1044909887320743944) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244369) (lf 1044916484390191124) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666164743) (lf 3506557) (lf 1044926379994841126) (lf 22541666164743)) (node (lf 837765199679471754) (lf 1117004867438575632) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843415) (lf 131955086458924) (lf 1843415) (lf 1843415)) (node (lf 16712130775) (lf 1004410480989077554) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 107214597963816) (lf 1098989367538319434) (lf 1140973577)) (node (lf 1499191) (lf 8855274908481676066840) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1135017069474971702) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 122609640243282) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 1135007172595253302) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 125907840344261) (lf 1008916278163537948) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 8043744299713359953998) (lf 16040927463) (lf 16040927463)) (node (lf 3522857) (lf 74774038904840) (lf 3522857) (lf 3522857))) (node (node (lf 2214830105) (lf 6641530507245635469328) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556239) (lf 1008908577555300392) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194287) (lf 1004411578487455764) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 990873289130475540) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 6272640672762163413028) (lf 286725)) (node (lf 6509830161) (lf 7895909104260166680592) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 117661166649384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 990873288056496148) (lf 1974385) (lf 1974385))) (node (node (lf 9740061023700435124228) (lf 3441023) (lf 1044926380263669798) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 8265105194513416765456) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101255833) (lf 1117005965339246636) (lf 15101255833) (lf 15101255833)) (node (lf 16577781943) (lf 1044957721042681906) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 13691543592) (lf 1098999263142969436) (lf 1204243)) (node (lf 135801968418983) (lf 1117002668952191000) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 927851486883987514) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 120953527566399) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345582600) (lf 1080966176089964602) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 56630687948871) (lf 981896879422521372) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 9150593980134220103758) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 882780301003620360) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3260771) (lf 801730897383931940) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 810727101253910544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12470512453668972421186) (lf 1080977167783411752) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896979) (lf 1004413778584485924) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885902347) (lf 1008913528579162128) (lf 9002920928561263624234) (lf 2885902347)) (node (lf 96218744414351) (lf 8043483061248158040088) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961290) (lf 112163609231406) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 891820484734795844) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 119857706909740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 8855446045267516456984) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 131955087179888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7453151213295266594824) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 119860459233370) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 9150593952646429409308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 9150666047623862812768) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 6567779561946705330196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 127005875364007) (lf 918833289694183440) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584277) (lf 109962840096812) (lf 14161584277) (lf 14161584277)) (node (lf 68727329415221) (lf 882796792805621798) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537279621) (lf 1080971123154092056) (lf 1098976173398786098) (lf 10537279621)) (node (lf 6863008549520194945170) (lf 1134990677302902808) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810525) (lf 1008916279774150708) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 909835982755938374) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268876933) (lf 963865988708352046) (lf 10268876933) (lf 10268876933)) (node (lf 1532061) (lf 1080949679992406044) (lf 1532061) (lf 1532061)) (node (lf 1876069) (lf 1135026966287581274) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 9002749773083725561864) (lf 3375385) (lf 3375385))) (node (node (lf 1286299) (lf 1008926176385433690) (lf 1286299) (lf 1286299)) (node (lf 12175256455500754599946) (lf 138546786959400) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 122604673761288) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 801722101290909716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 765703199876530214) (lf 10134560903)) (node (lf 57728185999369) (lf 927851484065415184) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672326) (lf 1080966172666970156) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549861) (lf 1004413778987139114) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 127550597431352) (lf 9731956875)) (node (lf 11363716797751741530132) (lf 8043591147639215128600) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733389981) (lf 9150566944242804670516) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 1044946171204460618) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 1116991671687995444) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 8043591149838238384156) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1117010369023246422) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 9002776794681489833992) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 900803498021683216) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 109963377033256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 1099000913752653832) (lf 7584211051) (lf 7584211051)) (node (lf 3195219) (lf 882786898073387028) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 286727) (lf 3293533) (lf 7748380198661611896868) (lf 286727)) (node (lf 417827) (lf 9297861653864642740240) (lf 417827) (lf 417827)) (node (lf 7584096335) (lf 136352864600104) (lf 7584096335) (lf 7584096335)) (node (lf 70926084186217) (lf 81371108990996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84122371432583) (lf 13691805731) (lf 882798990016839722) (lf 84122371432583)) (node (lf 25841409253391) (lf 9298140877041540218896) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843353) (lf 1117010363385823276) (lf 1843353) (lf 1843353)) (node (lf 66528306077753) (lf 122608834625592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570224147) (lf 123158389325864) (lf 5570224147) (lf 5570224147)) (node (lf 135252212596902) (lf 1008918476918358040) (lf 135252212596902) (lf 135252212596902)) (node (lf 8657838173) (lf 1080976073238118458) (lf 8657838173) (lf 8657838173)) (node (lf 3187075) (lf 127550597431391) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 13691846851) (lf 10268876937) (lf 10268876937)) (node (lf 12027736546106338197510) (lf 1135019266753396764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 9298276019115222040654) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 909801898767892488) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3506535) (lf 8560090981101837107236) (lf 1597587)) (node (lf 125356406513826) (lf 927820693310373904) (lf 125356406513826) (lf 125356406513826)) (node (lf 14698602707) (lf 1008923970718318632) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 1004423674189283364) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171595) (lf 878287699444989976) (lf 882803388063350834) (lf 1171595)) (node (lf 1433745) (lf 9297861658262689251352) (lf 1433745) (lf 1433745)) (node (lf 138003542139083) (lf 1008918478394753070) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 1004413780731969604) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004497941) (lf 131948911886371) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909034) (lf 9298239960631389061144) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876163) (lf 981897981886939214) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 9002677715489687502856) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 136353133650040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 110514274869385) (lf 9298275991627431346204) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 122606687084582) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522875) (lf 8117306064141126238228) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 891802893421166628) (lf 11074183301)) (node (lf 1035923583015338118) (lf 8264952072126085890064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810581) (lf 112162266054700) (lf 1810581) (lf 1810581)) (node (lf 13724936103172250681444) (lf 1004418176765280294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771571773572) (lf 107212853018652) (lf 107759387836472) (lf 85771571773572)) (node (lf 8929061901273685835922) (lf 112160386940952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 981896881033134132) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 990900776048754758) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925125) (lf 1008913530592428078) (lf 12147925125) (lf 12147925125)) (node (lf 1482909) (lf 109961632120860) (lf 1482909) (lf 1482909)) (node (lf 7047258149) (lf 1117024662405972080) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 7748380183268449107976) (lf 3490073) (lf 3490073))) (node (node (lf 14832345237) (lf 1080987068958376032) (lf 14832345237) (lf 14832345237)) (node (lf 120410416455883) (lf 1080959575597105192) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 1004411577682149384) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195211) (lf 801722104780570644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 801731996895559718) (lf 13355835527)) (node (lf 32438747504683) (lf 1117002668415320080) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134471) (lf 123158724870188) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 1004423674591936554) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 1134992876326117404) (lf 9003002007648207601732) (lf 11745222795)) (node (lf 16443154611) (lf 9297969744653746339864) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218701) (lf 9298276004821570879540) (lf 139103322218701) (lf 139103322218701)) (node (lf 909407) (lf 1098989367538212938) (lf 909407) (lf 909407))) (node (node (lf 1253401) (lf 109963377926198) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 900819991501651996) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1135026966556016730) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 9002812823478508863496) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 8043465042451602014224) (lf 1269911) (lf 1269911)) (node (lf 120960038027460) (lf 1080963973643681832) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449960527) (lf 765693306889125908) (lf 7449960527) (lf 7449960527)) (node (lf 3342675) (lf 9002902902068126203924) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 9002758795676143108132) (lf 1138821)) (node (lf 1466531) (lf 109960826781712) (lf 1466531) (lf 1466531)) (node (lf 184725470445646) (lf 119860458373160) (lf 184725470445646) (lf 184725470445646)) (node (lf 13577380161132323242088) (lf 1004393987374891044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7379382255801213173892) (lf 783715955024183312) (lf 990885382684344362) (lf 7379382255801213173892)) (node (lf 11142328850567594852366) (lf 9150666003643397701648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101141145) (lf 1080987063388209196) (lf 15101141145) (lf 15101141145)) (node (lf 13872496543863466164280) (lf 122609640030264) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094675) (lf 138551552344104) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 8265069170114444247064) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 9150566947541339553850) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 134148204101727) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 123158725419104) (lf 3959660571) (lf 3959660571)) (node (lf 113812943986823) (lf 8855364982673246896156) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 9150593984532266614870) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 9002956938666584981512) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 891802890870915108) (lf 2483101701)) (node (lf 1368103) (lf 1116971880478507024) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 1117012562409111592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 90167202013220) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 783715955561054232) (lf 1098976173398360114) (lf 11476787339)) (node (lf 16107552912) (lf 109961363652632) (lf 16107552912) (lf 16107552912)) (node (lf 120410684874907) (lf 9150593962542034059310) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1004423676336767044) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 138549404860460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 819740897712603164) (lf 12550824091) (lf 12550824091)) (node (lf 1892547) (lf 1135020369217814606) (lf 1892547) (lf 1892547)) (node (lf 3358995) (lf 738665109437841416) (lf 3358995) (lf 3358995))) (node (node (lf 1279039888305635348) (lf 1008919579315667022) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15638012101) (lf 13422133288) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 127558314950719) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 747678905762365460) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 8117513238520078680100) (lf 1006706695)) (node (lf 22542605918217) (lf 918834389205827600) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443482309) (lf 1008905279020367916) (lf 16443482309) (lf 16443482309)) (node (lf 13724936103172250566708) (lf 122606687453222) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112160656146564) (lf 878297595318222876) (lf 108858899480632) (lf 112160656146564)) (node (lf 64325255864371) (lf 1080947480969183256) (lf 64325255864371) (lf 64325255864371)) (node (lf 1567320846287716380) (lf 1135019268364009524) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 14020102025498824900700) (lf 108858899685446) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 981870486713892892) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 981897982155374670) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 9002758780282980319240) (lf 3440925) (lf 3440925))) (node (node (lf 270351) (lf 1117024662070427760) (lf 270351) (lf 270351)) (node (lf 120410282221707) (lf 112162266054696) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930661) (lf 1004418174752014344) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342667) (lf 909808493555810324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 909818389160460326) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 981896878617214992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577650839) (lf 113263388508204) (lf 16577650839) (lf 16577650839)) (node (lf 7986896983) (lf 1098971775352168490) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892968591) (lf 98966985670696) (lf 990900776921169990) (lf 13892968591)) (node (lf 16443154597) (lf 9297978751853001097240) (lf 16443154597) (lf 16443154597)) (node (lf 16980353181) (lf 1008916279908368438) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 1044950569250971730) (lf 2056415) (lf 2056415))) (node (node (lf 18143619751945) (lf 1008913531129298998) (lf 18143619751945) (lf 18143619751945)) (node (lf 1459221259480481796) (lf 112163609083932) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798663) (lf 1117024662674407536) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 945830694041878536) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 9297843639466133225488) (lf 1826967) (lf 1826967)) (node (lf 5302214671) (lf 112162668757032) (lf 5302214671) (lf 5302214671)) (node (lf 16175194347) (lf 122605479067668) (lf 16175194347) (lf 16175194347)) (node (lf 3473751) (lf 945837292856688660) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8117333094534983532580) (lf 1138823)) (node (lf 29140078338053) (lf 1008885487810969616) (lf 29140078338053) (lf 29140078338053)) (node (lf 184725470445584) (lf 138552156323880) (lf 184725470445584) (lf 184725470445584)) (node (lf 7986913395) (lf 882795693293994020) (lf 7986913395) (lf 7986913395))) (node (node (lf 900803498022609028) (lf 927831143100301328) (lf 7453367404769078444074) (lf 900803498022609028)) (node (lf 16040452267) (lf 702645107706527768) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 1135039055815114796) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130793) (lf 7248535608) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 100066497314860) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 8265123213309972791320) (lf 66524279136297) (lf 66524279136297)) (node (lf 843843) (lf 113263389507662) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 6567707497755597504520) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 131954818703472) (lf 6107389979) (lf 6107389979)) (node (lf 127007486173319) (lf 8855401011470265925660) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404873) (lf 9298167939321234718810) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 1044909887589253128) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 1044925280483213348) (lf 4630814725)) (node (lf 56628540153895) (lf 918829991159250960) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728661) (lf 1135030259721961512) (lf 1728661) (lf 1728661)) (node (lf 16309182643) (lf 1004396186532397094) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 837759151089598488) (lf 9002920932959310135346) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 981868287690604568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 9150404814656219037748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 107759388057668) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876947) (lf 837765199141748782) (lf 10268876947) (lf 10268876947)) (node (lf 16845856923) (lf 927827290380107804) (lf 16845856923) (lf 16845856923)) (node (lf 1925283) (lf 1135024767264325718) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 7748371176069194350600) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873654468628) (lf 981902379597906006) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1044945627757707400) (lf 119852807585832) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960523) (lf 1004392885984198664) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 765693304271880212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3342709) (lf 9003001990056021557284) (lf 4764852231)) (node (lf 57727112241161) (lf 8043618164838932889616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269451923604) (lf 927841584031383596) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 122606955462698) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 109964250284060) (lf 115455969345592) (lf 5301739535)) (node (lf 31339638464533) (lf 6715425574329711493144) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 8265105214304626065460) (lf 14832853197) (lf 14832853197)) (node (lf 1056891) (lf 945866978798223434) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 981891933230809140) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 1134992876326191132) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1135020369486250062) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 7453250292487068925960) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 684626310882066448) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 1080962874132037672) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314407980) (lf 1044957718224109576) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260753) (lf 81371108671508) (lf 3260753) (lf 3260753)))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 91266713321510) (lf 22541666164741)) (node (lf 1053944579064422562) (lf 1135019265948090384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761481) (lf 136353133035564) (lf 1761481) (lf 1761481)) (node (lf 16712130743) (lf 1004411580500721714) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 102265520603176) (lf 990907373990936658) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 112163609051160) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 1008918478931623990) (lf 778331) (lf 778331)) (node (lf 137455464202462) (lf 1098993765584724050) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15369609413) (lf 1080973872201596956) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 8265105228598277226574) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 1098953083654176776) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 6862891436130552741904) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 1080966172666970152) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 909808494965243924) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 9003001981259928535060) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p34271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1404234446d8a0211b2235c50108d50f1e1b183c687970d8c1e543c586c60f12216c3650859144627e8510a417085490548598a0e21628f2c21323c908b6108822ca3430dac8d051a386d6468a8d6c63f235946561b59194a2bf0d7c8af518d86ae4632117c211045d466e1b5919aa3070d848c1405186ce01428a8c36722a1464e2839192881b142c206427d842a09f2140c215050109fe10a827e87070d9c1c144bd8a0e12f21f3c36b07cd0f861b583e087bf0dac1ef44078a16101a202c50b0809102e285840a84a3084c128424d84260932129c21304a50a0e10a8282854f02dc15342c7842e0b1a165c217059510de1b684368497084c12543a786d20e9a23dc50908f50b3e10b82ce8593085c16442cd842e0b32142c21505090ea61b483a8874b0da41d243a186d20e821d1c36907450f8e1b583e287cb0dac1f244c58a0e1312260c507098112fe28384be8987141c261511186d64442289c5050a2503ce1b480f2a3af08548eb42f98aca0be2119c2110465489e31186d2a44b15743365223830220643a5c8670e9548860ff80ff03be06da127c58d049d1d863b081eca43f00f41bc521da3820de290dc10d06ed48662ae85ad242f14d433647f9903e1fe23d0c8670f4148562678ceaa427194c908c379241f1ef442e520d82160dda905c29d016e0a02904c74310b9481e2c585830d450aae37f82ab03f503ce03a858d075103be07980ef0061481600e852f0461480e29b802523394806108804523ca14a411851ff832e06ea3aec7b30eb947f62c185b0a3f717e42fb8544a3f3057c18651f7903221964338864a3eb160c2d651bd8ace46f28f9c7970f6947c637986dc86ef0d7c01e813523820dda8f7cb07010229ba8f6c0490bc547ae0f78190a3d3011403480948f031ec43c051e783ee06428f2c06904a1478e2c585870dfd0afe10782bea3c320e4393c8130e4d477e021818f0135477605880d7006206bc1b6836b0d66139425e51db86d20ec42c083a4a3b3084c2c1824ca3af173405f8282a3ab1c0432586d2846b08442b282f10469474e2a6859aa3a315341bb51cf9ad635e42648d70a39b1c0c36951c38422470a3dec8130f7908ce2b380530465472e2b2866ca393043401d82e522b6454c09a474390261d0a8e3c6190dfd08b6025822c8fd7156410487eb0fca212c437876f10ae089c8e2c3290ca5470e0258234a3831efc3a2c7b10e8946fe2b0861aa37b014c11851bb8a6614d436051b18a5614b436051178b1a445a17cc21105f246c21bac35f0aa60dd28dcc0d90dfd46de1b4850b0a120ea205cc2ad017203dc1f151b5815609da3cbc86f0f2d46ce63d85d91ae946c60278232a01746c4130825b201546c683a8257206946be8d785590aaa43d28d7d0490aa2412a8d6c125086d0c061ac8300a35700e41ba808523531c8c3db51a780720dd28d2c36900de03dc1d4424f842601d4151824ea34702d41f051a1834a068c1f0519f8a12059401881a103f529ce20a840f14e51e36441878c8eab205c358c8770ea9036635886af0a89035606a801701b14676109824ea33702d41f151178426445a8ccc55d0cbe16b28cbc1990955102628580f70811465605a83e4a3271adc21984c0903b207c40e51918ac2463e0258230a31b1ab40cf8330a3171af42fb86fea313141c35f86fe80a301441c1518785ba042c09b51858a9e089a8c1c57900c60e428c0c257044a45fe043917d8ed61c8e4388722a2f703ec0695179a2ca1db28bbc7f111061d1a420c26504491c563dc86110e2a21042ee51758e1e1ed21b8c35f06e145ce293883d10de208a8b8c6cf0ca945be2dd85dca2db010408280d2a2d706c409b437986be0de28b4c3750bc2459e3dc916590c2210238bc71710b619528b1c68902d60c428b0c5310a5a0bac19a82cc8f9b1f3443787b4831306240fd515f8aae00f41bc515d821a04da8adc55905ca08a28acc20103da14443af88831029455e1b28623021a10b28aac13722a71dbc3a0c84b0e8145460268382a29f055c33981850d3245363a7881f10d5452e1de809ca2930d640aa86750606451e34c91458f3e220c43148598d661302117c561045d178e05980ce813f084410a8f32813b027c00a809c8bbf1a7c37f45178bc6145c2ef471b8b761782389c54b0e461c9c389871b10b220e4329851d0b35450e17b8fe0a2830bdc1758fd0a27302cc14d8280822f054408ac117022a07ea3bad1390ee910263018408a27f142c301840ca25701cc0185113842e0bcc88940098012000c89547798a16102238fc71f0ef11f2640987c8a27b0a6c15b513b90de1f323e0c565223d1c3e38787c0800f001c0008573048144e64378832a26f16f42dd901c8eff21bc3bf51358f861f3a899c16103f544c638b87eaa25f0024000912d8ae20e3a41ac71310691f0e38987c2a25716ec1e451298fa221843f451278ac208c2892c21104591f5638d87d4a2471e1c429875884630844118512190de1dd288fc2110469447634c864e8e67214c399416582ca05a4018511b82ce058c018511982ba056c018511780ea094288ac507079e10220f4c1e903be1aac19986d50f4a220c43942a784260a9c13e5113823218d41655111834606941f2510f8a961a3c327422584120892886cd25082a2992885c06d00e207ea1b9c35f06e5) (ReplayFast.packedGroup 6 0x10542078a5319ba03b43ca84c70996339c35983cf24721de425e86010bfe10cc2a2479588da316c1a48cc117c2036c6768cd516da13bc675841514a6103c66e9123199608043858197225a45043ca87ad10aa0ccc37382af0c2e329412c8294a25b03b45b68cc1032e316c4b28287037a1d4c3d283330d4a1ab467384e5079e101c2618397019206a489644ef89de144a236cced19aa11b492091b519d5490e1e7840883bf21343c687a503be0a5a8dac415236907a635586d503d221cc3c68296a48313c4289446d88da332a671c4e90a2511b65b68ced19aa33bc3818c5b06aa17642458ceb099e080420a840f14a6337428580ed0a22206440b87f510621b5437286a50d52339c1e781ad080e07ec26283850726054c210846d19c548fe0d686bf098548ee8a0887ca45f1d44402512384de0abc65240db81b60d4c06d896912ca2db48e48ceb2246131c2658cd519ce1acc91c922f24761b7432e8ccb247b47ec1bd83ef0c360f542cf8544a477294c675841519d948e633386dca4671d540de512381b62db48e48ceb2466294c100841519da0d241588c5b198232940cb826f037a448c14452378aba16c291ac197037948be8e48ceb199648bc5b692330996339c66a837b07de0f3c66e82b5081e33b2919d22f01b6335462d8349055e3304652826f045a030c13e901ea46302d406b522f81b613cc66a522d89d6144a8cbc045232d48ae3588748a453074428941df83be0cca913c0670131485623e83a695db17cc14c46a78b06479233bd1310f7504b635484a881b708b4665849301b604b45768493199504b66778b6d239233ac10084cf0e0a04b43538ccb08fe14446718819102e055c33b87f51062489c23451dd8a221b548e8c831102d47262458ccaa36b032c52951ab8f7a1d7a8d3c04f232f158488f412d845a04b265fc49315d91e2e413881487af1cdc40a412d9996124c09680db868e332c6778be115da1e2c263848b19d613f410284c919aa339c28381a50196294c06d819b80ce010404a406780ca019c0fd40db8102332c23f8ce302ae06942838cd506f633041ab81b112d2259479c8f37063a32fc1eb8f1b018a033401e911b06e607ec3df80db0e8a03fc09b872f03361cda1ebc1a52326052c0a0843f059a130425f86f307ae446c188478b868e33043558c5b0f16294c1018081091633ac3828511102e206c41887330daa176467682b1194a037407f51878e321d7a3c5c2b50f161c0c676478b8d560abc15a8ca519da09bc2ec828b0daa1e2c43f412d9996124c09651858332137c673459183da20aa096cccb0b2204b24b3c5fb081516465b68cef0b22131c267851319d5164603c8aed17c233bc5b681fd091633ac3828511102e206c358878510621ccc424859114a621d40ef81bc82ff0104067801f012904b65768be119de2db4665848b242a07f4665848b08fe33ac671870502ae144440c881710361d2c3c288311092164452980811e8205fc225844d025a3ce47a389638aae484a2c8c96712c60abc15a8ca519da316c2f685d905161b5c30b82730a96194c2c8882f0a4d46060628030a2e317ec30d516988020ea28adc045224945663829149899e14428a0c81d0a2144e6092863f059944b60f991dc9117012408b488989fa4562443c35f22d11fae17087ea910b0d7c8d540b986d602e2441c037230122062a8917090ef0c848a4487583fe03fa438c03923a121be10491c890cf0d7c8d348618b8646d242dc4ff232d214e1b0912c90a300ec8ad484b8412461240fc03d230d204e17a91409007085489c429786b60a5a13ac20d04e909e6106827884ef083413b43cd86c60f321c5c36107150e461b0839086070d6418142438416090a120c20b04810916105824485330d6c14c429386b60a4a1e4c36307910cbe1ab832e852b0d6c14a42278412089a111c209044508a610482288583083c16042bd841e0af23d9c03d06e510ae1b2842a871b0d841c6438f86c20e3a213c365084d10a61b28428895713fc25544a789fe129a39dc7b30e751ebe3d987ae8f471ecc3d1478b8f661e2a3bec7b30ef91d463d9875083db207c0f64113903e044a3adc81f0eb51ec640f88028e6b207c39a474f903e1d3a009c7b100251dce3d887728e531ec4394479b8f621e6a38cc8130e31203e409880e8fc3204c3f047ed90261fb2424c85310a11e4e42987928f0f214c3c3477b90a61dea412c86710491cb6433872c8feb219c3fa483190ee21d23ffc8770ffd1e9e43b87a68f3b21dc3ce478590ee1e12413c883104d1cde44187368e57220c395471d91061c723fec8830ff91fc644187f08f4b220c3d2479f91061e7a417c84b10b52036425880c9017218440547dd90c21f723e8c8610fa117d643885f48fb721c43ed476590de1d92386c86f0e191f9643787e48de3222c378482d910a1bc2415c8890de120a644386f0904f220437845f5909217d22bdc8310af52096416857a904720bc2bd4527904e149a3b3c8250a4d1d9641185268ec720ac293475f9052149a0f6c76503d91cee3b381ec8e731d8c0f647378ebe07b2089c73b02251cb639c81128e571cdc08940ad8e5a02b238ec72b0159004e38e80128e331c6400947118e22004a386c70d00250cb61ab832c86630d5c198433386ae0cca254c4ff0951119e280846688d3)) (q (ReplayFast.packedGroup 6 0x4d96386873ca6c705ec1bb53618032009c069535f8b7a17729aec01f01a54d6e1bc91670bb94d6600c802701ad4d5e02c9334810701640bd8082a6ab1a3c329522fa45e06129a9d24f10954d462b8805b0b32021c209838e8447088c9a7d1790bb94d1602d9344a69b15c49a5c6110b314d2604391e10b314d1e1f983c8a68b0fcc1c7513587e6002489a912ea68715c42cc5341a26a0f2299fc10d02694cf63679306a6771b3c4435339839a035a99bc6a10b554cd601c83792352021a999c43909851f263e4875ea6631ed41bc532f84ce00e43df87b70e5220d4044832123a54cb63948088a6570054118530b84fe4c2c13e532982ae4a8c993d14d03014c9602d8088a64700ec0bd8261258d4c8629d866ca5cb20d4972531f807e493c113531d80b605ec04442858b9a02fc142531b8b7a1d9298cc5c307914c5e086862308554c562159313a2621f1a676c54f19da212a988c55905b6089a987c50301ca07b28a9c10b05b2454a38cc7190ee14c3601d82df02f6454a985c533003e094a984c6c30ca94c1e2aa822922f21c6a982c55b007e493c11453038ae20e2a980c4ad23294bfe03583a6a5fb02ac2e183caa5f70edc2d952f9824a18fc16752f78abe0edc8a852f5a2ca1782979c56504614bc6312810b25e20afc3cc87970e86215c8e2d1c502694bc618e831f25df04d49048652a5db18d41645153826a454c42552eb8ae24ba602d8390a5cf00ec09a9153044d4b962b891d2a5c700fc95952e188de0ec42c083a6a5bf2ba457384c915dd4b6696c8226a5bb20bc32952db84524b6632992d7905e1dba96ac0b304f91f0602287c0a5a701a412552d186ae1aac4134a67a5a2299c698841314d5299e20a840f14cd4b465368d3308223522967c03f194b0dc46528224a39318f48e452cd8d561b52965c1ff03794b2601b82610ab20b84963c08922fa089a962c05900720224961d1a906e544ae0fd811f2255474633981570e1208140c087470e9e1fc4435846b0d320e140d1c58f077d06860d686bf0981039e38291d08123039c0748030811f068c0d08091011e00c2960c1970d560cc295fc37b08bd4af633d815906054aee1378ce6a573133c0de52b782ae19cc23452b58ee61d8a568c40f15a14ace2ad8378a4cf065c9338ce6a563446c01882c306214abe42487589a6b353c2078d34a55b103c5bf52ab840206642659233a4661442946c20125194aa619081550cea0c0a8d9d1b31ae132562ca90e696bf4aa464a84cb16bd4aa626484cf16ad4a9e0b5847a955f132455752a5840a0612951c6730d29047e091811f03f54a8658a84cf15454a7e0d283d509852a366c2841115194a7654d84111b1d4a6e59884c916454a6638585d90d52132436a529785b23efa92dc2810bfe496a541ca831b4e2a5c2088d8a95072a0c20a8d878826361a541ca93081e2a0a94ac60301ee102a949c4151a9512ae35684aaa523352c53784111a694a3e53e8d73082a35da946c1970d5a132c1999267a4ce06f22dac37b09e632fa2d9c5b30a5216d2945c13f028e00c2944c041019d4a1e02c8242a50b172c1415283825e07f40dd52818d521b524b2c965038149fe6b984cf171949f60b1830ca4f70aec19851d18a22474436952798f461bc293bc43708bd07a613781e8a4eb10bc37984c0a4e70db41b584bea30305740ad80cd230149c691581b6a4df0b6c198526d898649ae0f88778a4d311b40de52678eb61eb2932c049019d498e0f884c2a4c320d43db525f8086019c018525d80ce025292dc5cd0ef149662c483a6a4af0e5c20352558aca470a398c28104fa173439852538fea2062928c7ff102d493e6528378a33f031c8cf524d8342068c018524b82aa0612924c1fb060a0ab291ec6810dfd472631c86fea36b17cc14b5133809e447a676c59b19d720d43b54ce7832e1aac1994cdd8a1244ca66ac37b07dd332e1378332998306946764ca58ee61efa62dc1f503212f8688d831296db1afc2624a538cf6056423549698d6206f24b2c7570e96060243fc7fd0ea51cc60d684c288db1d7443f40db8e620d4c5b6873108da33548e48ceb12d225948da8a530822332c66e85fb0c3616942cf80d901b6131c2659249247a339a06dd1c919d60804236873101b62f841a482b118b63304652819701ba09bc0de87530eb21e34399829304ae03fa924c4c720d7197436e44ab833e12aa162c2c5061933be0af831290eb160c8c2473188da036c67791c919d646d4529841119aa332c66e82b10e620d1c43a84c70992339c1bd8cbf879e0fba43acc5b194a33041378ccb19aa2f8427a8cbf10ea425c7b1826304aa42ac835859f230b01a48ce4cbf84c2425c43ac0c504f91cc68da8a5308da0ac465280dd18b64724675841119ba332c66a820719de036c5b68355099e32fc8c2807910ea1cc435881bd0326066467386bf19d9461665280dd17c2461443a8f790e5e09543c68293248f0a1c7cd51858bf62f84130826504ae438483d859f0762467407a840a997f11b48da8a5316da33bc8e48ceb099e0ac465280dd199633541038be1197e21d439886b1230a06f265fc081197d49162c1919ca36b0ad4236514182ae0612896c1a50985448e2c683a68f2b066426686a9095511b623683530f2933b61e784c28f2b33b466a846d16da13bc675896912ca) (ReplayFast.packedGroup 6 0x192c09785251dd212941eb85bf100308143d8c7090a2247dc34c45bf9aea13dc5c443d7898e141427d850b09e613d45d48b9b11de0814384851101c20f5a292c3eb27410ff626385050a120bcc0b7868d0c46155c1bc87b50fca0434215849b0ce6055c3dd882f0f7e1dcc3a2913b0f2e0d7c6db84fb0a0e457432a81b103fa066436186a90e0213e41fe869902f60ca41908ddf044e0afc1d98e331d0e3b549dd85050a160fcc292888905d63362292c0a500be0f24292801287fb066443588630f6207b4413885b014a0ff42df83c8821f3c543d786230aae0de43dd882f1c1a043c4008654821f20147068f150f5e188c6cf855706f21eec40687b50fca4484387836f06be0bcc6db86f70a0a142427d83270c96113c782849f09463ba49df8e73021e13640fe8b1f0dba366258fc20d02ae19cc21281810e8e1fc439b846b01460a3e02f870c821f1a34179816f0a0a142410287090936043c58f914e821f14241798709040a36dc27d850b0856003408781810e8e1d3c39b886b0d3219c433a83911daa03cc729828f048920167068f150f5e188c2ab83790f7620bc3278801a75e4f023d7cd9f1e2a155c1bc87bb105e1ed43cb87bf05e636dc28484fb0a0e3be41b691ad1d0e18ac21f8e0c8c5718943a2855706be0b7440f810b0caa194c0fe81990c560b0415f84cd0952055440088050f421ebc39d92a900ba339a6cfcf150aae0de43dd882f0f7e1d143da879706be0bcc6db85090a0e367c77c836d235a3a1c107862508723c1421f8e0d05ba207c085865303fa06cc15f8739099e195239cc5050a1213ec283850b1b2236040ac92b701c21fd439c4d9f9e2a155c1bc87b50fca188c216810d1c1a367c9e0c44f1e09488e0ab82050e0a488c2884d9f85e63c542ab83790f7620bc31187b50fca109c216810d1b3e3c429dcc329229d4eb6346849a9b3f131c2ab836f02de1bdc28285090a0e1b3c36e8d9f0caa193c10283270d1a1c248a7849b163f01e48e842f3a7823ba478885bb163e3aec9dc8f05275a3be424f800305e63c54311842d002200141e587cd06e90bce9d68ef927723c149e08ee9093e2c7c75d8f1100064db474393c51c1a0bcc9ea93d31c65000e2dd87e922621f443dd83cb00060dd29ead3c505f238329e9d3c51c1a2c7c75d93b91e0a4eb477c93c11dd2127c78885bb007e0dd43da913b0fca0f2c9b680ab1d0e39cc31a811927014f1658f8ebb27723c149d68ef927823ba424f8f11007a04341ba87b50f7e1f943a2842d026a188c1688f1524aa4f129d6cf11163e3aec284850706da46b4743843f1c1a00f408583750f7e1d1409a82d105ba0b649d68f14a7a314ac14153cf80d646da9e6c0590e192c7e21d8ef908a23c549e08ee91e222c7c37b85070896124c78293cb8dba127c3678d46a79316ec24f83c4a787142428593c28e2f1c5c3dd4b6399a22d8c2658ccea78701ac1d783a2a7831424283850b27823be49e18e0d023610dc29d83e1816a0f9a1efc5090a0e142c1f083df004e14ec21b53c7a6ee1efa9e1c5090a0e0dac9e08ef9235a3a1c085850b234602d478883e907ce3aec2958553007a0de43df8745026a0b4416c93c2a783141c28591a3016a3c441f483e71d7614ac2a993c11c1a043401e83790f7e1d1409a82d123864f1671982df1d394f06285850723460fa405a83e71d763c442a9853f0dfa186c1b58b1f031e4f046ef53c3a38638ca9e0c5050a164a2c249805514ce03ec44253bf8a0e142c05f85cd07cd4ef631a82cca7770fac7744b1f963e4ee62278e0d089a3c5421c8ef9021a112c75d803d22be1efc3a28135276f0b9471993b585a208b29d9c01f019d038e2078b1081c30384071870ca76320bc32753af8d9e3c4296fc5050a0e4b7a9d5c5090a0e4e6a94dc5090a0e142c1d083a30a66007c1f3523989962c32904c25725892c969048654963f2c7c37b86dd0df62c7c3518f151e0a14142838b2524724a6c9d584c90c962b9a9d5ce9d15de0c94563523996562ba43258b28964b3c142828507069e2a9a58fcf050a0a141c9d59239275e19a4553caa727622c7c2678b24a763132c2668b2aa75f4eac1a792399e0a1bdc282850715d22b9c2648aef24721154228843d1c1a3aec77c91c3021a0ddc78885551c654eb692a8e32a7573a749d48e3305be115470653a985a249528dac0e523694e9e37b86690db94e969cd845e846b011411a53a387664d6a9d0c5070a16468a6aac40f1aa935f628285090a0e142c6c88d93081e35f29cfc11b086d4e763a28136a7370db48d6539985ca089a9adc06b07454ab638286d6a247154c9ad462b8c561aac1604b7980ea448a557d2ad16f12a9e5538aaf15514e5e9308598a72b0cac141539380c609029c8c29b23393c7e78f82db05ba3c6a78fcf1f05ca3cd29c7c58107494e3619a91d68fdb1bd425e47998fda1e629c5c6f90c354e2619a8282a70f1acc25e53858a664672675c549269a33ac11253838b7618442ee5381866a0b329bfc57100b60e3a9a2c57126894df62b99286a6f715c42cd53798fde4dde3a28134a54f1a249535375807e08a29b9c67706f14dc62ac8625044e0afc3cb8768a6df06f434c88650ead4db6088862d08594dae987882aa6d320bc421530187d64c0202ec20b014601740095367893e10b238fc71f0f7d))) (q (q (ReplayFast.packedGroup 6 0x15c42b98e45263639fc08592c7267705ec2b885730a2a14749b181350c521d0c228885d26aa0fd298dc5730a2a15ac284850b01e60e8433c8e411b820eac085817b06ee18a2963c5090a16373c0798dc0a53b11542c781291ce623bc2b985711c8a145428e83f50d1e114c314929b807e484a8dbc2e11c8b14242858e8f01e63912477c5090a1623ba78ac0b305013c46284850b26b53c1608280949dab115422b4ebb8e521f2a6b3c059258d115e708805d136237ac2a785070a163b5422b8e151ace38049df91a31df237c41f58dfb050e382c01f933a9acf26c46f5820908ae01742a78ed50de238546b383630ece459430885db1d761b3c6fd844b1c150f86283850b07c13b562dd85bd1c024efc6f8445788ae360e21e8e0488af26c46f5805d0dfa141c2858ed51bf6115c7058ef91c02127c30d86111b06350c1f983ab1bf93be6283850b07d2468a38ac71506f13b562a786f1007e0de43db88350c223b542cc4ee986a6033a76ac2631bed26c66d189b09d771d7c74ec7bd06e1359e28485070c461894702939b1be526c602e8e731c2a152c37889b10dfa1bec2858df70d461a3c6b383eb07da38046fd8e110c36184474e8d8b1b760fcc33c8dfc9acf38546fb868f0a961bc402584c70a0a1424283850b234638041b18e1103a2035c0598df1237a37ec6b38b8d1a5235cc1b882010382124c3da87571626377c3fa81570c46187c2344e9d84ce219c930934a9d0f0fcc6994e73889e26c2719c5bb0ec9383638791829bbf08342a4931a93632e4c4d84db79dda127c77e49b180ba1bdc28485070a161bc47088e0b0a92368c70a86dd0d9e36dc8d18e0106c616ec4d889b31ade127c70291ad1be61894293882f221e37da6dbce0b1c22368c70a86cf0dee1b7402e86fb0a1636dc6ef84cb1c1a032c6fb86a30d1e4a72706ce1500ba1bec6fb86a30d1e2eba6efce1500ba1bec2838df70d461a3c6d24db79c2a017428286fb1bee1a8c3478daa9afb35f45d64da380964bca6d0d26123a5193e367864e9b3f11547624d9588aa0fd26c2c6230ca50be617c8f18910701644414d7d9b46132c6d44d3d87e61292673c57300b2097c12048418a9e21025cdc54d06f12e4e02782f522492c7e17f8e4891df15cc2b888059c2e03cc71147af86f634ca378c5090a1615cc2b88ded01e637f2366c7b522764d1a33cc5090a164e8a314c5090a1615cc2b885bf9c9203cc75444a3870a0efa1fac5090a16396c0798edc87231424283939e8713142428585730ae20bce72880f31da1043e24f936c8153156c9ba405f8c6a4e0202ec7af1d76043c22a8e0d007a113478283730f6a1f9489d843d1df2043402e805f1dd2018624f83f3085a148c1e2405f8f5e3aec08784551c1a00f42268f0506e601743db87db0f6a1f943df82f300be055c21e8ef9021a0d7c6db84fb277e39cc10680a900c214741c48387085a004c25180a30e760814101841880c302a43d78ebb0a0e3c442a993bf1ce616f410686fd0c36043c21e8ef900be1154706803d089a3c141b9805d08c61eec40687b505e6055c086835f0c8236dc28284fb0a1601843b2862907220fd42698d8103fa06cc070873a87eb13ec283850b0a1e209c431869107ea103c69784911b090fd66d084911a850e46283850b07f20fd2054c7af1d76141c7888553277e39cc2de820d0dfa186c087843d1df2017c22a8e0d007a1134782837300ba118c3db87db0f7620343da87e5021a0d7c6db84fb0a1602a403087650c520e4428785bf0de20fd63058d828723141427d850709a2366c366860b0de102a6231851d0aea0e1c21684a10de2143c309841680bb1efc3da82f300be055c087844d1e0a10f477c85090a163b540798e53041602a424f80611dd219e402e87fb08d502a628585091daa03cc729820b0f7620343da87e522761efc179805f02ae1ebc75d810f08aa383401e844d1e0a10f477c810d06be36dc27d842d0a4618a4313846b0ff61fe402e8ee9078a0f2c07083f5015220ac39d850f03fa134a02ec50b0a1203cc729820b05e6017c0ab87af1d76043c22a8e0d007a10f477c810d06be36dc27d93bf253639cc1d9805d1bbe05dc02c873b014e004a030c05f021e1134782843d1df21ebc75d835f093e108c77493bf1ce63c442de85530ec9017e3d78ebb021e1154706803d089a3c1421e8ef9021a19041798db70dfa141c28588051dd202d478883e70c360dd42998d7d0f6a128c250870f0fca10ac28e862700be3b548db806b1bbe05ec74e405f8a0a142427d83910716018402f83f911de124458f8d971b2a184c3488b2590ca20a258fc2050e7616fa477c5050a1234ec2078d3c900b1ebc75d810f08aa383401e844d1e0a10f477c810d093e10a489887bb06e51ebe228810e8b7f0fe428786f0894b018c2bc838e87fb188c592915c821f3c5437b8507021e3aec2258f0508763be41fe83e906f63ba49e58f1087fb141c28591a31dd2127c283850b1aae0fcc76a83ab1a450f5e283850b07e6127c5c9410f9d3a3c54087803d1c1a10fc77c86230aae0bcc2278f0506e21eec4178f110d9e1954193864e821f3c542ab83790f7620bc3d78623021e0f5c9db865287af0bcc78a87af0c46155c1bc87b50fca043c086842b02ae04a42108d9f06de0d7c6db85050ce6117c26383fd05c6) (ReplayFast.packedGroup 6 0x163c4d88565242606cc21e81791d6604343e08dcb006a3a340bd931d0e4a1d044388134a42706cc90984510f82372c1338e8ca42706cc2288e8d04c6114471051b7821a18b416a8377063a0afa8d6c33506213b2659f840f1689393695182f18fe2218a0d9c54d087a06cc178803d06f21efc3b98e4d1b4638ac1318e6385be089a726c1b3087a3a5a0d9c58f1daa368c0d98e4d1c72098c7504e5782de1ce2726c54d007a0de43df87731c72089c16f8ea08e73010439c4e3f8eca16dc1f04d958e124aaa39cc0691e0906ce2a6800f0dfa1414285858f03661ce413182671b4636fc0208069020a026404a849902de063c30d84571506043419283768e73003c6d18e1d04ca371c11ac04100d2041404c8493012906ce0bc854d0b1e115422b803d06f21edc41a934c80c30a6c13e400f8b1e003c22b89b11c2e10fc727854f041205e41b0817300c2396c31184531c9208d41bc87b50eca4d6c72b40618b1e3b54007ce570366393c0bc8d951c92163c11a854d06f21ed40308e51089a396c31187391c9a1c3c1b081730b761d940078db387e6214a6d7c33506a91ce60bc836102e64efc71f8ddf1cad01866ca81b30252131c22f81791b2a39242c782350a9a0de43da87e5227606cc72787391b5e01847264daf8366393c6ca858f1c9208d40bc854d06f21ed43dc91650f6e20d41b08173277e0f8471f8e570b6e14ac29d8ddf0c22176c31685970d86390434682ef0cd936560d98e4f08a2112c728812902f2365477c8e4c9b2b141c28583f3093e34bc95f8d56836706cc21d8e48836705e41b0858f0a9a08d41bc87bb105e1efc3a287b50f2e1424283836d235a390410784210e7236bc27d8439087a394472d82dd0c4a06ca402c16f27591ce62848507021a042c727939b1c810e260138019019d08d601e803f1362385a0dac035263905e60bc854b07ea153422885be82f308d4963858f071220144d88ec9036a0e244028233036a0d9c39c83f51b2a163c1c48805136205e411a92c7006a0b4409a874310ba4c6a39cc451036b16fc2c78389100a26c40bc8e6307ea06d46d98376836b08d4963858f0712201476489b08367207c90983770caa0afc0d981b50c56133c39c4e638b7e08d4963858f071220144d885651cc63b260bd8e449cc705e41bb887185a2470a402c5090a1620121c4c58f1cc6115c438843f071121c611a92c7006e153c104817306ca21c41fa862325ae392c76487650ed246dc39f4ec98b6e0f849a98ec8a5af142428580f310e20fd431183650a9e08240b98e5726b61d9441992d6a6b716dc2dd83e11c9921c61b28e630b1e115c438845d0b7d21c611a92c704ca153c0b985090a1621c43db883525ae03cc9a3d34b1db14b5e11a92c704ca153c0b9934b1cad16fe284850b0b7d398e0bc8235258e09949868e4482f304340859347071218fc0bc439184ca153c16f930d001a4c8a11ac6791c9608d429988031cc60e443e08e2326b61bf42c78ed90c360a1c96b8bc28f830bdc3e0535b8cf2184476c53478a12141c083810d086e0e2296cc1cd24c90e4611a853707ea365433c83909b2b142428386230c4a0e248d681788723365471182091c960fd42a582350a6a14cc0b9858f268e4b6422b839107c20e2476483650eca4d4e2e188031cc54b666ca8e2307ea152c01d82e51c8a1a3c13192d8a68f215c2a591b726374d5472252d784c639126cac2350a5223be0228230846b163c9e792d702f24eac1c48e4511de388c4d8823507ea0b8c3478d95237a3aa26cac6230a9a00f490948ef9c8a163c98d88ef05c2365422b531ba5ae05e472293cf0df6163c9a38ea91df23b2498d845708ba0fd4351868f05da036a9a3ce4504c64cee2a7803f26a54c6e96b817927560e2472293cf2636114431183f4a637098c2a7803b044e1da410493ab07120d940b987650b763b6296bd3cf1c9601a40fb86fb05720c44128529d8f2e083c3b282c10b6e4e52927c04123cb041404c4db385c63912477c2df1c8918a608c81cd02a105e6284850b02f105ce2b885730b1e391431483f51daa15c42b98e450c520fd40b982d105be4954477462982e6163c17082e30c511cfe13282268e2700f41bc87b50f2e042c15f92a906ed1bc696b82268c5326c4477456f8e461cfa290c03b0269147e3dc91650bb505e673f80f31c8105ce2b985711c8a47949d58173258e05e401a8389021a4cea1c4c5090a16393c0798ecc82f305e4178c58f1da905e62c78179253a115a0bcc5730ae239141fa868f02e64b1c133803502f64cec0068713011105ce2b985711c8a145428e85050a121bec2c7929d0de24c6c9a3817307ea1a8c347849b0772484c3144173a3ca15c494e86f1263615cc722851508a218a492793ab0ae219e4766931b021a36cc2b785150a3a147c29084fb06f20ddc3da87bf02f205cc3f28745085a10ac09b846b03321fec39d80e107120bc44778263044d0e26282850b19b211342658388a68f47949d585710cf23b3494e86f1263604342b98e450a2a05bc09a87410e861eec42e934707ea11441bc8628a68f145428e9354a6374c6c01d88eea637163c4d8803d237a18a28f2c5730ae239142b581f70df60c4494e86f12636392c9a3803523ca373a9a3c5730ae2391494e86f12636392c0fb86fb062215ac8f2929d0de2)) (q (ReplayFast.packedGroup 6 0x1da2835c6f520d552f6a5e8b02a477133c91d547d8dfa0474a3e478b86ae1e2aa35c12f28d553962c283a8a6674ccc26254e381da101aa70c40f1ab903a60748076a99301c4a6454df864e52a2a6ec5850741536e074816700ed5366294852b0c09345e0cc81971a2d535e33393aea9ab154c99a54c98dea1bf4a6454d3816202bc0fd53eda7da2862a68c04d019d533e0908337058d533603783a4a997171c14040bb817607eaa64d1e304a504f688c813d0061531e0e180d6a98b17148cd54c3802a007c06b478b89fa1e2c9e0446d8d5213340cc846c999f132466754a38c961c24a5148898996066444452eb86da06844e552b9899e4bac95c54c18b8e09fa993c67302ae4c9c34c54bf8bb2335aa5ec40f160124b6271892ca97715f42d7413d827a0642a5cc5350a761812236c1bb08da4752a5bc1550cea525a987c197261d52d6188830f02ce4672a59c705025e133ca3554a98e020804a5454b188660f3c25e54af80920542a56c213042e0c3aa55c5c71e2951ae0fe85111032205c3a586b128d60602a54c4cf0c96528ea518510a94f15f42d653bb8c024eea49ac01d0056035a496c43327c524ae45988b50a891b8649989350a891a6e495892d0a891a5e34d86e10d2d529607c81faa947206440b886510621a5437291d4a94302dc1405177a2ee4a92a4fc46d037552763d38760a9371aac19744a380f2128a91dd23b259948ae915849aa93304348aa522b885e4a9a0bed22b02f9525e9938694a92b009c01080f8862b05ac18a53ed8a1a4fb2956c1fd0e02133c91d92ac88d3056423454938df21a8aa21c415081e28ba9e9c2050406287a975c7550a2140be3848c40a0574f4c815902f20c53aee02d92eb1d76021a0e9c1d3288552460978180a91f01ac203502f85ba0b9481752bd86920d44166527986b219ec93c92bca91b05541804711810e1c8c388548b840248d2a44c12f24e1521e339846aa90b05540c0502ba7a63ec27e5cfcb205549c60fe92710301520e0978186a3c3016c8f09342a90319d41908698a8ff0e4c302466b8cd60dfc2b4547d824207eaa3cc0ed28f151ee8a68184a8f302c405a93c52876101aa3bc42f093551d6298852f275951ce086842aa8e306148a68694a8df05ac189546d8e0e21daa1cc021012d4e4e2bc9392a28f451c95e5281824250e278fc40f178107560cc92692501074e10c8f1f1e5e0b647b741c1877a026a0dfc33505f5061e0df81d30381060e0c381d5030551ae0ee81baa8d30b949825261a4c20dc2a33ccdb14a2104467454658d46126aa31c49b087211ea50dca21143651862078a1ea8bf01c4128545d85ba3e92815d0511f5a0b74815545b816250baa2cc1d107dd515e1f780d2a8ab4edc1a385e2a8a72adc0978b3aa8a31764695544f89ca1b72a26c1ad0685512e03a919ca35346a404654498bb2307aa23c57319ce1dd63ba8598a88b192c6a754439e3e3d1aa20c421257d50fe32592a2a87b06b40d28354a87701cc23a83a6a8730cdc16654378e02192c34a54358b321dd412154338cea05542c853b3802a4ecaa18c327176150be0e380cea8330124a0c542d8d52209aa15c6cf190150a605881c701ad509e02d9334a84b00d479c542386420ca45d9542197662f141908ab0a83f074406a541d89e613dc06a51e1a3c2021aa0dc64b21d51e2e356878aa83307340a88027019d259609781fd12c9505e08f8436a82b19d434c5413a356457aa08c3b500d64e3a642c4111909503e8d48866a81b0fac8cd4b25964a1a62a05c865109d502605980d2a6cb4d9409b5407851a3c52a02c5730b3220cc41c91210f7a001c1bc54038c4a042c1605397a72e0de2a00c71f19cd4ffe0859380a7fb007c14042238aaa088a978c2e325e1221e2a98886a6ab152c9aa464f8aa2193a041c25b01054d2e2a4934aa6e30b6c9b851538076454a986c26726194c8e16f9322a573080495c53fb8aa60dc29e0c20127814e8626593a08e7f153c39f53f9820a4a22731c03b1cc54fde2a6921ea69b15249a653838a924e0a987c35b261d4df63848876908300dc420529f84be4df2273c4e7253d33062738cc090c308344304851841221429fac045224d39ce0948e729ca7003c72953f3807e0de29f8c54d10cd4fbe02683e924614fb6609841118314fae2ae86a1077a47f29f4c57d0afe1bfa9c8c58327214f9e2af9150a7cb138c9f243018cea0c029f2c42f27c529a66a08a69082234ba9f1c1a509814f8616f82e31e8d4f7e2e283e6a7bb16141d253db80de07ea9ecc4151a4d4f5e07481faa7ab15cc1204fcb9f960b6c16c8fee9f973f2c17290bca7a74f4c86282e51f994f4e16d82d920054f2e8e482cca78b142c07681faa783132c28847e990161fa29ddc5ff0a89137626e8512a76f02cc14153af8dea1b729d6d11903212e465c8840f173d4e860cc93a0a74708040dd53a1840206f29cfc3f31ab54e5601d82e507f94e0631282bea6eb14142838d4116f6133c6a3536785ca0b7470d53638a12141c2658d60a6b714245c2535389922c5298ec10d26cd4c6e2078c6a8f8304340858e828c6714242838633086d06ce22881b30f823b0296bc6350cd9455601d9155044d4b1e16f8bb0a42707348f647c18b1e3b540d987c108a238842a7817924264d3441d87730076398c74647c188a2) (q (ReplayFast.packedGroup 6 0x1c8e751811b1d860024709850309fa00d46098f131dde105c30391911c760b7c13095890f9639dc391876b2b0d39de2af81b51db60eb473b4eef9d46046c7618eef04c23052777c7e30e521f6489d8c131e263a8c0048e1302f600d408d8ec30a0613fc0da80891db6002c1d683c727ce0fa477755898ee600d416f82612b0f541478b5583815e02d43bc4c138a0613f4ac5811b1d861f64387913b08523b6c78b93031dde0fa46098265182b46f471d4c138a0614046018c1307263052981c50309fe16ec1e24e77ab0616bc2c08eda9cb3157c1dd91288853140c280930282370024709803d2b2210a4281850109fa1ed43db870f0fb6105cac48f1307620ef408d44298012384c01e84290a8e0de43df87732b0e3c4c2b08f171c763a8c731825505be098472c80a91bca01a49c882871ced561e27e85030012384c01e84290a8e56341bc4eff84c6398a214c0091c2610a477f803d0a0613f41b987b50f6e1c3c3ed84170c0e561cac48f12ab0f140427e95831db6160423785ab091a34eaac1c5030a020e2c2b585ae885300f41b98677085144a678b850309fe0e0c1f4843b1dde3bfc2dd83c5225210a627f8501021a10a2004c0092b0552c669391711a3d046e6f28edb00b60e32004c5030a02002471d855b2962379408d8edb00b60e3438787b510cd44be28184fd225d046e0048e3b29623794ac38e5900ea0da4109850309fe4b8c3da913b0fca012408d8031014202d41e38eee823713fc2808107023610a477f54b18086002471d850309fa4b8c3da87b70e1e1f6c20c80fb031e0254281850100aa01ac1c68edaa25f4b8c31884188277140c27e94b08013563c6f291911e26013c108850309fa04148c78f170a5e184420b87d90fb61c3c89d87b706ea00248978eef1db602d40359265006204ec04a559186ea3c5aac7c50309fa464478993f12b1b1edc3ed958b882e56263088f16ab0f016412b958501f654ec168855b00720de43df8729011205bca0c55858ab6095c9ab558388a63b0aac0c573253e0c842cd557f8c5a0afa1e5c5bb07954cbe2b980590f6a4cbc8909286aafb10542098cd894cb299469284111a3d0a16a6082850ef155ee11c941504d21df443655798cfe1bfa9dcc20301024ee2ab9c0752ae555de2d1859d0a8919f633e86a2a217442c1295571aae20b9416d8fc8aaeb2b840408a44aae716341d25285867a4a12ab8cfab05ba40a2ab7c5330a5616c296dd1c9059118ee2ac92da8c6f18ec31b86fea2ab0b948aa54b1a5c618c420b54878b060942318c7dd0f7118be318862f0dfd517635b94b095db039457650198ce61a622d3c157290d0e8e07b8603074610222d0c5a10b4e0362405c39325290236a2e901881170234000808a89af457c40584d6aadb162437f556ba7d216aaab4c21305590e8e8eb82ac80df01bc1d1556782be0642ab2c36b06ce0fbaab1c4052ac30e9c0378778aabf01ac04c555d83fe0752aadc65f0d45556637a861aaaaf167c2d280d88367168c2ce80d8827306cc02e4133821a4b9a002c139000a04ca6cdcd9b1b5213345d25555987e13345a253958ab24e52041c035010554962ad9524a91b0c84a46473f806e1cfa496c6b7125951be344946ea8971634a2544e78d76139a895c3692255554e6a48d4309962dfaaa8c7090a21553e2ed954da2ce0dc2366c5c301561b32aa5c0190042026aaa4c57d0abe16ba918c3eb2461551e63b8c7b081e31f2aa2c57d0c09202e40587b8aa8702f425b81aeaa77156c98f424580c60912908c557007a484432b5537aa76306a5fdc199032e2feaa96d5372a5a099412b90848b0f161c12655418ac216baa9fd03f050e426298dc5bb0b7a424a843cc71263631ba7b2cf6504ba3d227aad0871f3e09747aa508784ce096c843553daa7e4104a9e8f44aa7f54fca9e82551ea954fe7be825720fd3c7e78f8bc2aa7b098412d90149e3f3c7c5dd553b9832103c6095539a97a2c12a7ad4f51a4d4c660559318aa6f3d447a082591f3154d65ad9533881e2d4aa98c26104ae4202a97c25b202d54b682d825f202154ae08695298aae0ddaa8ec55720c5403602c805b20193d0e8098f531e863cc412e8f369ea7547413182551ea55476a8e8f7aa02754a4133825b04c2404aa94d5272012097c81f552784ca095c83e55258aa6153483055238a9e15542ad90f0aa43161c8ce551f8b0e0a8c8ce551d84b23d2aa8dd07f050e419aa86c2572a1954663128654aa2f3d9412c8f48aa2b188c32a47cd8f9a0f22a89c5ff232a538aa88cc0d180a103c605550faa1e097c1329006aa1f408412b906caa1b01648bf550b8aaa45fe01b917f044d46a643380392351539e10b94e6aa1300f44b14f2380763c8aa83c55306ed54162aa8226aa07154c8d755019eb20a1c79b54ffa11e0a1c81a471981561c62a5bc321296d53f63d58793236953ee00d802901ad53e613791b4a747066426593a2a9ef156c96754f5881e347a14ac26f0529502ea058616a9e7212430b549f879e101aa3ec0c30192446a233c67308cd10c6218849a834f1bd40d3947d06851b56a4f86d49a6b34d46a554e1a9c235daa3fc58528fd077618081dd066153c627086dca9df44e495354ed80c6090aa3dc15728f64a8a8a4c701229153ae28086730b2153a60948180a9cf51f40184e339c66) (ReplayFast.packedGroup 6 0x140c27f84fd0d9e135440487db22f61062269c07b009a157c787850309fe13f406b80a1016a3b9c2dd83cd0f9e1f6c2bd841880f7134c03d80090a56140c27e8ebf0c8e1da43ec8419082e03ec30386111d72158470f86ed07d63ab498187d70f36074437782871cc24edc8f6832b066a37e473d957128051bbe98187d70f0221446fc91ed1cc2134443046ed81f6507a323c52b22761f949818ead2602174e2138eb089a701ec0048ebf1d6a1b3c28184ff09fa134c75683ef26061f4c3e7880d0fb6135420c81b10af703ec06a44d3816a01ec00484d31d72158470f857b1b9204140208eb51d7e1b3c298852f09fe13ec27e9289285e06c40e6806709aa37e4018881100760b94083939c8af701ec0048eb509a63ae475f87e91d621b3c2b08e1f0a5600dc2e9857b050e39848eb8803066a391c73d825705b654143b8880f0e4515ee05a8ebf0a56140c2bd83e7191212d436e457b89fe14041e7857b18da0e4c64545d3801201ec75a84d31d7214ac8cd8ebf0fd23ac436785611c3e15ec2b08e1f1d7e0ec43e5457b8a56151c28185011d4e4a5402d8f15071a39843e285bd050e4bd2269c07b057b002475a82bd1d7d0f1e28184ff09fa3c549db8409247e36042458d2e860702d406942bd8a0613f430880ad882e1f7c406872280f700242a3807b015a0dc43da8c1303d50a6670981ce83d71ed43db870f0fb610a40e78efb1dae11bc08d81e781fe0fbc1e78112839f140c27e8611082d046e27f850109fa046a09dc2e50e7d046e69c848b1b21044e281850109fa34b42458d7e81ff140427e8d210916358a056c0090a8e02b421391310f760dc2056c00900f6140c27e80ad22be1edc3ed84170c2210e477d40ad8a8e140c27e83710f6e1f6c20b86111df610fc707407b801214ac07f871d0ac21cbc3da84d3227601ec6f08dbd260600fc08d8dd12602375203dc4c70f6e1f6c3da913b224214ac2a3850309fa00e433b813b2606106420b807b1c524c04712407b81f61ed489d93030a8e00e433b852b015a01ec967953b050e0b940898dff2602380a056c7bf0ee6131c3a285470dda078c0ed86e3015a0b9442893232a761764040921126de0f1a056c7b501f644ec981854700721eec41787bf0e521cb439592c90112095c056851d0e6a37d4089c1cf016a02cc73240ad8f5214043878503071a1dcc104879706be151c37786ed0dd2078c0f380ad05b602a414385d306661d9415e857b0f460c0a056c79103d61bbc14c87a90a021c3c281838d0ee6082489d93030a8e19dc3bf835f0dd2078c0f38331104a191c0898013015a16f413a46478dde1bb443588230c8d209610486ef0dda078c0f381eb050e174c05687650e1a044c411472b841244ec98180390cee0d7c0f181db03ce07ac04092cf2a760a1c17082db015a1c34395874703011cb607d81db03ce1d2c39680812a760b840c0472d90ca14043878503071a08242a380390cee1dcc394835f0dde1bb40f181e72592022412b88250c8e174c3b286250e5a004c0508df5039f073c93246478412151c1af80a90c8e1d942e886ed0dc64472323c5230c8d1cd610487bf0ee61ed41af85bd050e1d9405486478c8e221a1e3c2e500090af631282db057904ee29586ef0a0613fc0f586e31cb204ec73b8617078e0f14426800b0156146c3c68e75052e200c72a825704811cbe2a388671bc236f401f837489a71eec40684d31bc21c8c6ec44d38a8e1eec40686ef09fe078c0ed86e309fa1cbc39a8e591e1204ec26981b7255e185a39ac7bb101a1ed489d93030e4638ec7048ee301f602d496c472f8f76203439787231c5a0b94a9d82611d311cbe72c82e52a76098474f471d8a8e377438e8f0310ce1eec40687231e1d1c762a380390cee10e477b4445895a3b9c43387b522764c0c78740ff8012151c39a80ff06e21ed43dd87e5101a109c3918ef708723c0a07fc7350a8e140c280871d00aa01ac1b887b50f761c3c3f2880d071a109c3918ecb1d9e111407f471d8a8e1c743da83708e3b1f94213810501fe010c0c7809481ff1cd489d93030ac214ac07f8e251c5237a48af87bb101a1c8c9808e2c89a30a3415b40ff8e6a44ec981810500f214ac0f181db03d644bc971813b0f7e1dcc6f780ff10aa1cbc143871d09a239b47324def9c0621441438e6d1cd1134697187bf0ee61eec406877f00f214ac0ed81eb01fe1cbc3d28def09a239b6020945490ab4b8c3df87730152214442a4def8dd2078c2de828704f249bc05444d189fe13f46f78851260217642688e6c90ab0b846fa473580f21bbc0ed81eb0dc63964897813b0c2e215439a80fe9cb33964787467786f219dc2134e779e123bac9808efa9cb3158471b4e3b8a0613f420c8e138c620dc2213c62309fe14042134de580d24e423f4c4ff0a02188c39187e9084d1c8e27f84fd0e45304e31184ff0a02304a60ac0b50061304e3f284268fc702cc01847cb8a8e14a427f84fd087e11bc6fc92ff16f20b9401d8dc91c8e095c21c82271d6a1dc4367880f09a1046e27f85010c46046c1ba47238d9e134208dc677084d002608d8ec31d46002478987cb04c63052004c11b1d861c8c6f280470012396470947cb8e46379408d8ec30772046c76187231bca011c75180091c26140c27e8f170c22152420b87e30ee6398c71d85672251))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c72883a10eca1cf43b4915d044e06c412b84e08743142428581730af2017476883ad0741174e28a81291d6e174c74293ab08bd174e28a8f0d05ca00ec22285591e160dd43da87bf0f2e1d143b993810a42089c18e8e9a8a37156437895148a2b382c9df80b30092073406b845307dd13869fc8dda89ab0a1c7854445821a042c22244d380ba098c74d44ad8c4a188c222ce8527563bd2214c623085903461f4804d01a110765618b47025e2f7a0eec31b057619d435581dd10c650da0eec79f0f4a077220bc4cf0402039a1e6c6d10dce185a1d9c7ff0fe50af633086590a89078e100923283b716041d04003882e000a0d5c1ab076503fe0208c14815b10bc25f4003800602b428184fd0a0211fc6bf40ad8006140c27e8d3080a302b420540038852105c02884ff09fa350423f800280a3000c07f842f00a103fe0018417079e03fc0f8840324ea107207fc3cf0006105c07f86f5057a102a07fc00309f610bc26081ef079a1bfc239840a8007076c20b84fd0a0213fc6c8800301fe0f3c21e805083b7000c20b84fd0a0213fc6c884e109c62e746cc84c70c821ba40f181db0dc610ce93486d28853113400144278aba186a20ec1f509f61bfc20e82bd87260af220ec47b096a10121e3c6010736102a1d9c1a90061079e2fd94ba82370e54300840a815b07d423d407b880a101c37a926280a312f425f86f524d500260d68b6c8007105c08d85030a0213f400180ad001235fc6c4842f09c24e1a004c0ad0006105c28084fd0012366420e85b51ac50026241848100f6046c20b847f015a000c27e947700121de420281f106d212fc1e384e113a50026056841728ee000c08d84fd0dea12f426f84e11ae9000e20b84ff09fa079c23f8d41082e079c23f850309fa34c403d811b082e079c23f84fd000610141b48997078d000e03d811b03ce11fc028800909fe13ec37a85fb090210bcab584bd1dce3bdc22584271d72000c78741e7882e046c028807b0012140c27f850109fa270c6c88d7f138210742488d970c92079c37a93bb0866135426281f1080d079e28084fd082e10742818d7f09fe364408d840507560ecc0f3441d8a0213f469d84178916105a1d9c05100120ec41d984d51d7211146ee441788fa144c26d8416878f10143bc846f073607c4262838d8d6e1aec2a241cf8bf61de208dc1cf08fa073c08d83c6839f13f428081cf0236358a0e7c1cf0a25046e05683cf0236073c280850309fa144c6bf411b88fe02b423e84fd079e140c69840ad815a046a1c5c0ed0815073e214800900a2073c256851b077a112c26a85030a020e2c7588dd51d9600e402d838d0e1e1ed41ba8efa871700240288429039e12b426a851b077a112c269841d0715134e75384d31b990e2e281850107160e3428a800100b619dc6e4451b89aa140c2808ed31dee174c1dc8eb90aae19dc21380010a35174e77b84d51da6140c2808ddd00b6109c28dd313071913561d583b30762377475c8ef709a700e42ab8676839f073c08d4429839e140427e842909b634ea214c1cf082f13fc2808d38879b1be41ff847a839f0f340e783eb23290f3626f847d078f11fc15ec4fd1a490a662bf86810a8907ae175911e839f02b41ea83d90a0613f423e8d58815b13fc27e847d08fe3502028c2bd015a07ac004805105320f3475681cf0fb21f942e9846f078d0f36308851a857b112c056c2bd00a21844004850309fa02b421d8ef3084e1f9c3ed8416815b014430880090a0613f405642bd8012014414c82bc83d7002402882990c22140c27e81eb1d4e1cbc21441eb80a21844004850309fa10ec0f587d9082d0a662a58298878f13fc28083eb095a3582028c00900a2152c75f83710f6a1c3c3f28429084e3b5c77d846f023610e40f343c58096033a028c00900a21f4c898871c80a301441f683e91dd60f3473a850309fe0f142db83c683d71c3c3f28429084e3b2a09dc7dd0f8901460f5807b0012134c26a87ef0fce1dcc3e184291dae0eac1c1805100a6383c09d8e3689ab1c7400444d39bc20ee48a841eb9d7e00242a5807b03d619dc01f918f1c6d07ae2a584d3098e07ac1b844d39df610e478443cd8a0613fc05585c3079910763e39131084d0df6171935480f701ec00484d306fa151c2b3872b0896184428d84d50dde013428184fd1c5a3b8c05a87230ee21f848bd841c8e471cfc1728e09039a4fba28dc50309fa4c0c20b87db0f9d1356308850309fe13f436784170fb21f7c3ed87e12276203441f8839260613542ed81b10a364d2c9f782651c491bbe308850309fa0fb41f484170fb21f7c89d880d26061c8c771437d89a6002403d872b0c22157c294850309fa1bbc1be83ed07d2105c3ec870f227610a49818dd11d8e3b8c97f87e908de3b7a377c6110e6a0ee43774781816a45b239ac6110e6a10a46e683ab0ddd1cd628184fd0e5f1f143ee84168e5b01ac1d7809a8e57159c71b854708a6383c3958eff1d3d1cae3b487e50e3b109c21d8efa8ddf140ca5846ed808e0ebcaaf464788025332269c07b0ace157c7188f0f0a8e002428184ff09fa013426983ed07d23c0c77386cf26061f4c3e7913b101a1f6c41e84d508321c6c0d880fb050e178c73844d380f601342af8f0f001213fc27e84d30362074478186cf0c8e135405080b5100e3b9c89d83ca8c8f) (ReplayFast.packedGroup 6 0x253a27bce3b09ea13dc4d94e3b91c213cc4784e37856602620f9c1f30dfd38c601f855b26e6043a717c67f061d38b68908e08851f02941474e29841215542dd92b50451389601593f891131c144444e1f806e15549a782249c270b84a9d4e0f8ab60892705d40f011138262bc94ec9c0725fc95389c4922b245c47c88fd122a0c6ca544dff86d20daca714ddd86d20dac6d948eb91ce377447848c793b225844e789d7118e537c4754def86ce0dac6e4c4f307dd22761578dc91bde22746de8dff1bde00ac00e84f501a537fe47182b1082623aa6fcc21b1e6d26061b5836d130200244ca4dc9836237224afc96b12be1c0c2ec81d49beb0da41b6815502ae25dc450d2a713852276015801d1142229c06784f1113922ae2ec92cc914336f445082b1081e22aa6f7c02b003a55940694de9864e47426eecddd13a9378646d92a711c9377626589ca9bb71c1c2ca93b89bb3417c81682d7207937561b5836d270d239e47384cd099e271a473c8e90992239a6e6c36b06ce37341f74dd1839a117a6e6c4f51b9300ac00e80ce9b7b180c1b4836b01ee10326d9c5fb0809366607b913e9b2f19fc188830f03ee059ca8f86fe9aff19fc18792072969358682590d105be3fa269dc019002e072c0d746318c62106a69cd43d067e46ea675c40f1809329625a845e8ddf55c43774c8b82aa0c849524c85a9a6529251aca35190a325a641c52b26413056613841118750f7607883dc9827548ca9290490a92411a5b6cc41064e2f7a3f1c21500d60da402087e296cb0734a574b19875214cc1f349d38c4a0b024e0c54d2809265e2a68573272d0f761ee87789187458c079485588222c62429c32902ae45dc2d348258bf65392411c15f28bd204631282d700c1202690e8004900f2edc515808115990c5634483148fff36849f846ef8dde412a3f9c39307151fa62e484af07c91f9e05f85cd05011b5e32586d683ab13340ea439d8bf60e7420547e1a9de458a142c27d01e20a123efc40f16c91f7629a852d0b611f5e284923c8fa74724167432d832e0cb23e6c623021a4bba0d4c1a9086a12fa3e5c2a123391f1e23c83a88f5f0cdc16747a385364e14401473b86b2055439d478f961e038e0718b0a8f0b1e143c7479b84fa09fc013872e8f2301642a693348e6b073411680c5051209f43c1901b1f4a1e9416a832e81770934125853327f902de13e80b701751cbe299853b059a52d2395c72b01b60ca45eb472b86460c9c60e472391862304018471d8b2a09aa088c1112afd1bc608893708ddf0864ab890bb05b23fa2374c5530a9a155c88446e38a9a5472369c5330a5616b21d0c3f307411ade29c85310b5916ae299852b0b55174e10a95688a2b19fc18844e185860c321c1c55f0b020eb42d8405380a6159c1c144d38ae61662256c6a1246d11162de85e087c30dc4907935480c315cc17f825d0b3620cc89087970486003415f405f80be38bc269805d136201846ed804522b60b448de82311d6e159401e8b9b1e1a1eec256882f26aa3a6a030c4e1088a3adc02f8e2f09a626c401a806100ba097c8c781790a56174c1f08ee489c3134c02e84451d6e4fc43db88350f7e1ca43da91210e1e153402f8e2f136200d40309351011205e4ac08e9a809f013c89344d380be4644717444580be46f4717405f89c2017402f84451d6e134c76893c31bb621043b691651df23b949c18f0a89a71384269805d088a3adc77c8ee500be3c2c89a8cea89c313842228eb70a0a142c33b8ed10a2a376c1dd8681820a299a33bc5090a160eb40ed4515888a3adc77c8ee507e6138428585150f5e4e7a28ac4451d6e3be477283f30a0a142c33b851506f634c228ac677088a3adc28a855f09c2017c20a88831ca2160c1bd85ae8cef138402f85050cb3142caa344e189c214562aa8f0a89c3181c2228eb71df23b9402f84e10a2a376c01b82250eda45948b78f0a8a2b111475b860709c2145402e8ef91dca142c9e183bb1da20fcc6024515888a3adc77c8ee500be05cc2cc883310761c3c3b98225108200046ed93c31b663b42270c4d3088a3adc3038ef91dca013402f8f0b0b76177441e870f0d02376c9e183bb020a3b4404c83f300d212947284445888a376c2ad805f0d024b3a222c55b007e017c22284d319491116082850b0ab600fc02f8505088a3b949df8e6f1e160de43dc916526be181c1de8a6689ab104c64144458a16504428a8ed085e7105461240618a12142c02c805b05e5017e03084e11bb6111433b865909aa0fbc02f868184c23a6a33bc05500b204e49c88e5080bf135475b8f0b2a760b442ad84e11bb6219c3df8729088a00fc030808929aa05bc07d941926c2382c16c805f1d0919669df84448ba70fcc5cd917510a513862708f0a8a2b0fcc97187b50e1e44ec2528e510b0601a48ce9319053639ba270c04109aa0a1c73793bf01660414a2b44d588a20186030844589aa39ba1d0c7cd25c50186786851505ca11149df8ee506c612b42ac80b30ba6138474286590f2e4a74160856b07420cac0308e508cb302cc172803b0ab21cf43b482270cee19644018e508cef1564172803b0ed2089c39e84e1016607dc37d85330cb2394414d83110499196601d844504ae376c8b593f889c302cc172803b277e3b941b184ad0ab208249d583351dea0a0c13e85b70a66)) (q (ReplayFast.packedGroup 6 0x7406f911f12d6276c0d188cb064e22442a0866d06ba0da41b5836d2406245c10d90432072406c81d90090c9a1914137827304e208ec11e823913161d8c4bf8009254e272c4e2849f084a40f4009844f02623ea20d1c1a3033b037c0dc85410a5e19b4017853d06ce14dc00e836d0376054422f819d123a22d437088d329be07f4097869b08da136c494419d86ce150429780df0cda0db400e81b9005e06ec0a8845f098e447c1b5835500120904159819d119222ec32590eb200a0b7c832419d8a8214bc336825303390ace1b385410a5e037c336836d003a06e4017815108be17644d684e9118d094e129896111b207f44af4253864e506a0cec19d01b623b44e489d703fa04bc35481990bb21b52120c1bb005600740f041e586460ca406d41e1856a033a0ddc52f01be1504336836706da07446e841b98372078471241b983c2227406f852f091e007488f849303ca090422781bb0a5e007488f836b06da480c4d08cef1e861bcc47c890f097a192c0dc41bb804a14dc1298f430375078606f852f003a447c0a2849303ca0784120c89d004a14dcab382531e8624120f0c5410a5e037c336814506ce0db40f0845e83cb14bc29b85b083c313d4015916c8377233c48a890e8373242c46781098d52105a06fc0df091e037c08481a38926268a084c34f01be042424988de8213037c0a481090926068c0dc8185132906e61b3836d08be137c49a41a3899e080432080e70d561aa44c0410981be124c4cc40df8212068c4d481090346037c47484f52ac9068e06f848b11be122c2769565131d0676381870113ad037e08480df13aa06744d940df8212068c46289d11352037c453889d129e37fc4db80e50be606e206fc0df037238ec4e78ddd136e17cc72341b98e0207f46fa8e5106d20dac1b681b9138e137c93984bd032607bc37986a508f653ac4e141b98e0207f46fa8e5106d20db427f86a9033207b4a19882b12ee19cc45040df81be03746de41a3836200ac00e80d7033b13a4ab241098372042426787050402144440a87a511ae0dac1b68185113a06744a189a70012260c95d8922833b133c38282010a2220543d2819d12960d144c292bb1251067626787050402144440b86b106ce0db426f845f24e604a40c981ba830b0664096c70504024ae2084c8d7005e00940158367003a0db408488af029a117c27a87228213235c1b3836d021223b40a6845f09ea26ba084c20503721c1446b850d09fa0d9c1b4836b06da04243a3874b0fe2206428884c708be05346f088e7001249cc25e807b11ba07bc37988e325a211ec1fc85a711c904260dc88d705a20d9c1b4836d02124a9c0ce81a3029a117c26384f509c604b433989a4825b0da41b692a7111e1c1410285111032219434a86490c861a643fa835d025a0614952818103c24adc4d241e1806a15b4086915d0e7a1c3c3f28765085617bc9bf85a6830b055c4d2412d8e0a0814288881910ca1a6434a88150ffa1fd440e84fd025a0acc120818503ca055c0f042b3840a1c14288881509fa060491181e503c350b44df412da56e26fc354812d03c220aa120c0350c8620643fa881d06ba0d9c1b5810d22ba1cf43a0870f0fca1eec214842b27e21aa42d3882b00b64dfc75583c30e19068e10287050a1a0d9c1b4836d1bc223940ab92a5030201e4094845f0936131c288881910ca068c34c419d86520d3c467410982120ca419088fc82130814382836706da067422f84c70a22206443281091916090446d419d825205340c0815511b50426102870509fa0b441ae836706da1e84084819d0566055433a948d29024aa40c08695041e042c2a5825f0ae60164094803522ba117c39e84c722421e5c3b2851127aa1ddc40a85f125a10ace1b3836d11b6053422f824189ea25ca0cec6270c861a52084c7a10fea081416892b7021206040aa89708213081438284fd06ce0db4094803508be131c28888151042090408481370e7a1e5c0ce82b3033e25c43bbc675291a274c34a419d86ba0dac1b6800909c6237444688db033a4f3495442418ffa131c01a836b06da04b4159800909c623746f088db25a21a64a46873b25520a442b6810b00ae097c12081370e861dda159c9bf08fe26520dcc8cb13b6081438481b9098e144440a88ad11e2138c4e582b311e2067c1a5898a915b0dac1b688ad0332065c4e58009131522b6465820513b61c240dc84c70a222054159c8cb115a081427e82b3113a255a159c35b0e6e03740728e588373232c4ed88d706ce0db422f8129029a23c415988170d6206e2456c36906da055c0aa8e02837323c44758205115a06e2475c193033249cc4e548ad91e214344759273032606da159c709040a13f41b4836b06da4f044e592eb24e612f44c5807b032607bc37986a506ae26f423d8411081e271445689d902ae19cc1598e6512ad235e46b844d2aca26ca46bc34f089a235a4b8c97508fe25c26f0c36906da19cc33a8de091af190473087050a1a13f41b4836b06da133c47388af11da002493984bd040a23740c981ef03e21bcc35286f506ae103423d88e311ca055c3398e65113a235a732c5f326d539861b5836d1cc21a9435586a9097a0d144c24e61882e039c10288ae9cb322b46ff89bc9cab0da41b5840f29c6264a728c35b1c8f22744a74e3b8bd617b46dec9b71b7a) (q (ReplayFast.packedGroup 6 0x41444ec21104260854a9e82871136095c130951a9137084c10a8f5904aa3d220e0c0230036070244bc31d062e22e2448d50f2a2e3cca447c0230422084c00d8f051e8522364b6831d117d221e1088213042a401c12e90208e9308043a4485b84b64cba410c6b329e11cce3998f528f8f00fc70747af8b121f1a1cec0f507391e7609087ae8dc7156c37147778a9e3bfa068c0b501a113860b184e08ec7137ca2e475d81664a121eec5ff07b903be00e828d005a03ba315c4ff0c551d361ac94328e931c1491d4747aa260e2a39bc50124f11cce13095268e4707f48a446e18aa6176a36ac02d12b609bc48d46bd81da1de234ec4cb10b51346268802c8d371f4498c4695847216549be46898052006c326c347019d174e13788fe862b22c48fc88fa83073ecc16a9030805b00b415885d30d120c5401681830d2a19344524695862a00b40c18415082626d2344c02d0ba60c540c188a9137610444e6464d881e227a2e9c2af00590c56671848b1319060e07b86030ba505f60978081030504262d49170805b246447a8689116e0c5449e8155005a042449f8213063a1a6c0f0893b06a20d3c4aa88d50d3a1994326953102521a540be469d805a084433290428d370c5434d893c862b1a2445b821704260c544a38157021224fc717830f061a254c33786f903ea1a744aa835306a2235449d8197064e522234ec689116e254c0ab802d021224fc35587010d7a254436a869d12311b5634488b70a02042449f835710f221cc3fa88270b4e17ac1c2840b12891af634488b7005a0ad444b88f50406020419494708d13085c109868923f224f2344c02900361a2449d834f019e1a2449d835112aa0d3c48c82110052084c15a88f512a217649fc953c8d3b1c0c2ec86d08d130424344893e8d37254c1088215063e1a6c4a886b70b2a40fc84c90e7050e246234dc109127e00a400d82b51232078449d8645869e033a0f0c2bb0c8900b60f0893b005a25543258953021224fc10b82131c5e24f4344c2bb123223d4322c21704220c5c10d9026805b00b41a988d483c300b41a788d4805b07844aa802d06a224ea313c7490e9a1ac439992208be306c40a8c0290036033a016c627116e17c44a981b1005a006c1688327025e054410b82111f8e0b6c7d446278be2254c0f08955021224fc10b821104260d4449d91f9127a246418d82bb204e086c47a45f18c8207844aa8351021224fc0d8802d0036125445b81510c9907860d88109127e00a400d85f10c4e22dc0fe86890252246434a91ff0eb621f432281e112a11a56267848d12991a263208109127e193610b8211042638bc17d893d12760c6415d812f1f8d189e36186410c4d191638188aa8c4f04240d88355042e08442f945f18c82085c10889530c9624ec2f888b70be7052417d45f18be2133c4a68ce3128117c647a81fd12a6042449f82170422084c19485f30be224f418a894705f6055ca7445f1821224fc4a981fd0be60ca42f8924a8be7065c4b4874882fb07f40be91fe8be3084429882130a72020444b90130bdf0ad42d64109868a0422219c6a9099a0664219410992760d1c46a82b3129206641a48955099a042445b81fd250604bc236875d12a612342f7894c821324ec084848f129904261a489550212192c24a895282130d244aa834711aa0acc08489488bdf0acc4a484cb0402208412042b3835a0aca2a0c3cf24d9077e13785ed03be185a29ec1fd2582133c3d6881d048114de38494148a5f1e1c3d54503a9c235ca27bc55b2a1913b601e855725e10f0e2e58f1486db406417885a686d72bac2ec8aee86d31a7437f43679a9a2df42668d4086bb105451642e9803a1ae435e957685cf00e444342b3842e085435f8342843f05ac3449462805f155c1bc401d805e123400e82b3005d007600e802f0922087a159c4911331087e72a821e80573dcc1f98f74803b227400e82b3056a00aa159d205240600bc297853712223d0c24885ae804b54047be401d803a1254017401d804a0074159809a805700ac00e8dcd01a50ace248802e84e719fc18942538e6e1d4c0db42418e0a1442087c0dd021d08f601c8e0a84771924321941281bf140c732402f805e037c6f789ae837713cc22f402f805e11fc0dd80de805f00bc06f8def134908862a693f70ae246aa10fc89b082210544c98ddd133d00be06f802f092606ee6f7898e83731c249e041a38fca215ca8a410f8ec21ac4965402f805e0d4406f402f805e037c6f7895c805f037c6f7810f005e0094015801d0e45067695191450601043e06f835302ae0c9c168867301be00bc00e8151034606e408781fd033a23a2087c673064e055c168801d005e05440dc889d005614f4140852f0a820d9c29b836d03021d1c3a4874f0fe21ac43ce886b256e169c0dd845f1baa190499486970e0e08ec087869b09de248a087c2e90442086c10f82e706ce0dac9a1883310721f943de810f06f23f8a11dc5710a5e0074168911f06ba0d9c1b58fe51fe23ebc7e1854d041200fc2e183790f6a1edc3b288350846166410d89288377131c275948311d106e61b3836d0e120814a4b81810c821d2c22f8819098e55420d1c0df025e1b0c1b3836b11c213dc1f7419d8056007427780d681bf067406f893882633e947de82db1f89037e015853d113a0a040ce89570a5e) (ReplayFast.packedGroup 6 0x142c8d186591c02237436e88df11ca35a246fc6590dee131c46e86dd0a0e142c8d18e0111c6237c6b588e5893e360a471c50711d1237e37b84c70dba368c6f58e110a160d3446f840f18ed237e283850b234638041438df1016609f48b6829b1b7637b412b843d1c0a127c60b48dd8cb2237c70846598a0e131c28286592756239446e91b31aea35a42668b8911c60d3c66848e39d120b4447182d924aa38e246ec5050a0e131c32c88e511ba473a471ce8905ba3c6246ec5070a16237426488e291bb142c46e48e78996133c6b743158a0a141c18a8cd691cb1bdc21e86dc8cb3141c28591a3098e1bdc282850909f619644728db51dda237c36e8da30cd2197c71388e71ac631ec6ac8d691ae235cc668828709421c1c2f5867305b2399c4168e810f4e0cd48c68d0c91cf141c47388e9919e232a473c8e50a0e142c8d18eed06a6237a472c6590a0a141c285849f1ad635a4471c40f1aad196626386f70a0a142c77e88df0dba368c71586690cb2234e4698cd08cb3141432c85050a16086ca9b48e18a0a141c5b148df8a0a141c28591b3239e236c2ec88dd881e357a46dcc790992320246ccf0105ca38aa46bc8d51c2a37ac16d8df291ab4d9c74582d91c79234e669840f199923462ca8c18919f103c5c584cb1ad5232e28285070a16355c6ac84cb1705232602c805b02f1231e00a935c918b152c2a78e3c917f188c3128eb3117b4eac73e48b9a6c64d6a331c4af194911a633d846889fb1c1427e91cd10f221cc43288270c1a1a4232dc6630cb6126245bc37b1a99046608c8b648f9b0b8c0bd87cc9127155c367871706e917c617782ca8ba70faca0f4315999e334214bcb69099a339200dc0950035054614b86e7199500a621783a68037006c47b85f1069e233200dc01b012a085c1098029064e0c644898e2f11f500a600d809511620c5418d84951225006e0a88095003600b41a388f30ba600a22a1c2e51f8d1346359944e862b085c10983148053085c10882152112406c16d909c8037134400d8029012a45c42d4890280370b442a18531003619b2014c8b9112610440148ce3116d00a604a8906803700a400d8ee8917709bca7e92ba9173025448448b7812a2432449c095112522d603993da91671334aae48af80b6461a456c0f5006122aea2584092ae522a62099460914f000400681348f931f241c7442d821a10b22c2c0b1298d00260d0940d0011129e35484c9104e205412044678b0a55b215ec4670766129a00ec01d057903fe00e80fe871b00741c64299803a0a620d5c01d0355229600e919e9143007492645a1803a16820d9c01d0365227e00e8be0913b0074aab489b803a55da44cc01d2759225e00e94e6912b0074a3e413d803a04f2447c01d2775023e00e808e81230074048488d803a4ac2443c01d25151cde00e91808dab007492f4689803a47ea326c01d2371036600e80d88c8b007488d4545803a44620b2c01d02c900c600e8030893300742a241e18d9e145a0e0c2e3105e1d048e2409f8b26377a04ac0950932070204ac095013e150c298853f0a72078418e831f12561254499445b879e1af20f0c09f03c207041a28921012a00b41a882b5126e24c434486ab0bda1c0c39b848112490ace1d885ae8383025404f891b062e078410b8213112e41bc16c82bb05b63edc490908105660d1c1a4892711a224dc22d84cd20f5025604f8213123e0784011801b0c9a0704322893306521a2415a8895012a02047a54689813e24cc0f0821312621adc2ca907c8c9b150c298853f0a72247c0e0892a8c8b085c1098e2e8bdf3f7412c8fa883c300b411c809f123e17bc04f891b0426085c2a18023042214c4014801b23f238bc45981e1012a2254067941901020d4c33681d28bdf027c1098217005a08e448f8029003638bc32281e1842214c41098539020a17bc7a141c1842e084c8fc409f805a0844109809f04de19340f081052a7a0ad41a28351130e17644c4409f805a027c11c8211042608543449006813f070410b821323f219340f08211042a221c36a9007013e024c4b746d58daa00b2443c1c1042e084c8fc81e1005a1a2436ac26f068a25b2344c64d04260854344906704c2041444d46898c9a085412b8255020a3d62326c1e1093300a400d864483c30704016828d042e00a4109801b23f2126415b868903c219344ad821b1119078601682390046084c10a801b065609bc0f086d5111a419c44e831f013216a406d4689805a008c10882150036256410d868912da09bc80d8887111e0c9404c85a912f5225e0168211042608e418b9008893307041098211056a12640828f42893314c429c85af09321ada36ac02d0426085411c888d04361b54836826320cd223601682390422084c10a9009200e0c5c36a41c1911a07040168023042200a400d8095113a033c1a3888f04de1b5444c88bf01020c8c6fc488f8422084c10a809f200d22360e0888f042e14c41098539020a0ad42d68e2f005a0844109889d2a7a223411c8897201122360168211042a25644bc88bd0bb20c8c4be901b069209bc4b6409f8422085480d825b013d070644781c1069e0d441a2889f111e00b410b82110a62084c29c953d02a20ad42d68e2f111a08e44bc85d912f92236016821104260854804900704de223244fc0230036227c04a889c913f)))) (q (q (ReplayFast.packedGroup 6 0x42c49a493f83ee1bec9d583110d4e0ef46fb8e151be637b42ab82d705fe24fc9f993f51bd524fe31285090a0e1ed43dd8797105e4e0432981070d1a1f7421b493b925607dc26381f908be4eac0c88911127637dc70a8df30c4a0b5c4498e10927b0c8418f932492774eac4048ea51cf2189416e893791263a82404d3ab10120b8c16a8e8a90134eac28285090a0e24dc083810b086e3714745861d02f6155c8af88090f7606c44179309154d24de49b893b0f2e24d46f38f1902f6541a49dc73d0f6a04d48af893982f6379a49bcdc51d1605eca9449358c4a4ffc2ab915f2a521eec19092dc925707dc37d84c703f2117c9d583111d1a37ec7628e7d05c6042c3128935126e372c0bd81350e86217449549378c4a042c74682e30d4e392417f93810f2e215c495c8811d8107e60fc892b126b37ec01d91911c4124ae01e803f232237aa488c911007a00e46dd49119bf600d46e541f983f22444493cda31c4124460fc8dfb087a3acc0868e8d0d4224c4282850905be244424d816f23ce14849f587411c921dbc12a95051d81244616f83bd1b9609840bd892a83f31a8421e8315098e368c0fc89110ab64c149f9931f0f6a1efc3cb8745124e0ef449b8935021a148449c8ea107de0a1c9df8e5e9273156c13081e5236e0bbc6e249359d2e09846eb49278d42157421e81f70a0a142437d849b23fa1f740b78313126a17c629081070be21f02488c6a1087a14142848e2b1bd60434488849b02de249a488ce1d077a0dcc6df87bf02f64dda0fccda30d42157421e88ff05a2244470e8deb05aa386c96b86c31c72154c47083750f7245942ed86070b6647d40fc491185a21a842ae8315098e156c9f987b922ca24e416f82d91cf24b5c3618ea1088a244472f493985a21a842ae8315098e37dc1698df325ae1b0c7088445122237c2222c287088924de6fb82611b7524d66fb82551bd924ce715933f1bd524c647f89311c46368c47f89311c463aa474784c71dba155c499845f1bfa4eac8af82e31cfe1ed43dd810b0c4a1e5c417952927fe0c8432949338ac223fc21f8ecd0c4624cc49a88931db124d647f803927ea373a499c2d1226524c647f8ea91d1e156c01f83790f7e1dcc4988e63263e37f417084551db924c647f8e8f098e07dc28486fb0a0e09541308e4b1b9e0ef49f586a700d20c448ef93a4925714842b781b4925300f4493d3c70f6524969cd8ecc9247379c3678de29243160c2d7491f8c9e38e248ec5332309246e8c7852b10052466295918e922f0dc43dd882f0f7e1d1416e8625103e19540d886c31215245617e82ca92234efc1f7442389922d0a0fcc31506f61bf40fc85050a0e142c70b8deb1c4238ac711820b007a0d7c08680630af20dcc3da87b90e1e1c348b29183094a34f40508e2707ce4efc71c85b719060ab470c85530eca1b0c22282710846176c2078cb4921f00f409b91c106e5242e282850706ce4dd426584c917012426283850911ae4e6c46c8e04920b0f2c008842891ff142428583b103b523f62ac82db2a3123ee76286cf1d8123e647c84531c2123e618a837b0dee131c36e850708a610ec70a86cf1a8e381424f88f79df23802476c6230c4a233e4678e2a91c316ec2de8e27277e386246fc5090a0e3a049cd8ee091bb4fe46e748db8a12141c744939b1df9234671e805d062a131c37e86f70a0a141c285837b0dba186c71c8a670d9e18440658d7c919f4eac70d48cb9b8a4fc473e48b99d020fcc73f485b80ba04e432cc85b27e10f7e2ab929a862b196418a850507be334426393a68cb30c5428283df19a20d3c46e43df85a2196492a85070a120f7c9cd8505062a35a463d850b2346233a32cc5070a120f7c9cd8505062a35a426386f70a161b746ba91a31b6e1b3c778849f1e010f7e1688507098e142c46583df0cb2468c45c46598466117c89985611ce50f7e46582d10cb20f7c45c86fd237e470a465c43d05a2234492a85050a0e0c546b4850b2346232c46d849f1d06073416c8e0491b73a040e682d91c01234616892550a0e142c46d91a311a1236e9ac863291a3141428383151ad231ec467c8df1197389c24f8e2a9173141428383151ad222e446b843f1196127c77882db1d01232e78082db1d0522e6713849f1c564eac21f88d6862b131c37b8507119e0c5446e88b911b623b447088cb170e04bc36e82050c82197c6b6850f064e4ca2465c3150cb2232c26588d081cb0d5c07288f5a93a332a476c31506a2237246dd23915450c56467850711b60d4c47388ed069e0c52476c507064623b2479cd2b0992348a478ca7f099229da472c05902f1233e47288ce91d701049ae809891b71964283834f06a608b446d88eb062923b660f84c9182d23ae2858e1d056a086c9f648e9803e0262472c1f70a0a142c0a281910926041453248cf919e196446588d1856a104450148cf8a0e132c47446598a0e23940d888cb0cb2233c46848e98926348a468c5051ae212546b988e911a20172474c49511c7124c2d9465991c623940d888dd0cb204a41a888e10a0a2c3c47485090a0a358c0ab85071ad2066493848e98a0a0c8c60c48e391ca06c447148e58cb2073447248e7a6a62c32472c5050a0e232c4678b8891bf086c60c48dd8a0a141c46e8d751ad213345c448dd91ce2e3c2648b868cb3131c37b85050a0e) (ReplayFast.packedGroup 6 0xfd214bc31503f20dec02181e113620a5c02e41f98086078422b89b100ba114c0fc82979d1a38749f8803904ca48243df83d71c8907e602181e108ae14140fc85090936052422989b108aa01740b98267052e148434782e10ffe3882290c04303c2115c22989b108aa01747628e3d27e200e490487bf07eb0fd41ebc72926490a5e021805d04ce036c3478ec52a7638f20fcc0430df6115435141e180861bec09481f9052e0f5c0f0843d0d450f5e09481f9052e4eac021805d062a0dec1eb8e8d1cf21534085837705ba0b6475283df9b4638721ebc31506f604a40fc8297275600d403c804300ba06d439287290e821efc465810b05aa04d20dac267006a02240da88e483c304a40f0429783ee01e40c88043009e3a5c42d84511d6507e60fb807902520644021805d02e61bec210804f0272097c0fc81e10d1a556c33287ff08a24b7c74682df124d07e6021805d025207dc03c81910842013c09c825f062a0dec0fc92c51d1907e6021805d025207dc03c81910842013c086831506f64c3442d892683c307dc03c819101371414284849a809f010c18a84c70a0a142437d86a3257e126a021c1e10086114c02781f9052e026c1eb88f68137010c04d8ef91ba50f5e0bd8ef91d250dfe75289391c2907e6027809b0086114c228892303f21b3c752817b1c2907e6708817b1d41013e02184510dee131c36e81e103ee114c04d819108760c541bd85050a0e142c55380cb07d207e402786cf1b6e29a20fcc043062a114c0fb809b03220dec58441e183ee010c229809b032210ec228831506f6131c37b8e051d2e375c0bd81e10dba2c220f0c0430876114478086cf1df9026e021843b013607849fa8e2a83c3026c0f0829703f1026e18a804306f60e041bf809b0876114c22888ff07ae3a3c76e8dfd1d9a392c171803b03c2095428d43d7862a010c1bd838106fe026c1ef852103c20f5a290c03b04321bec0fb8313008610ec2288e9711b23c047278efd0ab2095436782270ed21dc43b7876d22421d0c41791651c12195432b88fd088a18741908e831cd6148419a8107059d0f7e021845111f1026e03491fd092a026a1ebc2970086114437b84c70dba0c541bd83d71df23bc21ebd3950362242a14bc04308a21bdc26386dd062a0dec283849f1a8d07e69fa80431df2389a0d1c1a3263907860fc86cf03c24fd471c41f983c2010c228894283c3010c229831507d2013c31186cf1c223a84776810d00760b9498e87ef0fd64dda027c043062a0fa4228837b11fe1414283850b1dba3bc424f83f314d2360406584cf07ad010e282850903f2115421f804f1d1a3acc762862303c20ef40c7804309361a341ef91971c421564170865310ae1e5c314829687bf14140fc81e1031e14241de849b0d1a11540278ec5087e3acc31182d1127a38842ac865310ae1e5c17682979d1a07dc37d83111cfa1a9c58f811083c307e422a804f1d8a10fc75986231d1a14142838dcb03c20a5c168814d127a388401b855904c20f7c11386c30ede2a9c41782ed0ca639f419086f0852f07e422a804f1d8a3a3414b82e10c9d0a5e0278dcb03f21154762843f1d663a3414b83df0c9f469c71043df806e098428d4297809e07e422a88fa83c3013c6e581f908aa3b1421f8eb31d1a1414283814502920784710803705c2098428d8297099e13245b341e183f205248d3404f926223541ef81e103f211540278e3d11da36fc2ab803910ce1eec4178e3911260c94327493d809e07e2498c93503f123561ef81f911aa24c449e88ed0a0a063c28483bd09361a3448f85571d3a217249ed3f511a924c622a894291ab0f7c0fc845511aa013c71e48d591aa0f7c0f081f9087e24c42ab804f1c5623b46df803910ce258c3da87bf0f2e1ca4992893d02de044470d893b85da046249bc797022123561ef81f905a2235449b91a71b7d24de0f082d70aae0b441ef81f9126200e443387bf0e524c940b791a70232386a46ac2d107be07e422a91a71c790f7e0f081f908aa24c42ad803f27e61efc39483df263e0b4417082d31d16245c46a8de6922f063c08c43df83c207e422a825504c20f7c1708917126b063c495c1052295245e22a83df0ab64fcc3dd882f087e375c491951487bf379c72d83bd00d2477a0f0c1f9087e115428285091d2e3a94311855707be0b440f08dc7077a063c8cb849b1c3a1a349f987bb105e245a0f0c3df05a207e40f091a71c3907860fc84551d4a155c43387b922ca1eec41787bf0e5200e41ef81f9087e3a5c22a8ea50c46078448bc64f1d4107860fc84551d4a0b6c73c82d11262131c37b85050a16192c46a821b0dba3a8464d8c89081e078246ad32502de04621efc1f908aa3a9421f8e970c460f7c6e38039126d0f7e22a8ea5087e3a5c31185050a120ef40c7849b0d1a0f7c9fa8e1c83f324c426381f908be4eac495893b077a24fc46a89351d4a39e42ab891691ab0b448cb88d4926b24fc01e81f70df64eac18886a7077a24d47458e5b05fe25041bc855b12874fd471e49418216142428387b50f7e1e5c3a282bf026a18740b7954b086d24d60fb86fb27560c4435383bd06c21424283855722be1eec41789351c82018c4a08107086e14d430e852d0ca61a342d84941926a3904105915f0f7e1d143da803d0e1a04dc05081b127f124d68af87b50f2e)) (q (ReplayFast.packedGroup 6 0x1869d58e8a8027004c0218ea500c23874172814c80c3046400980431d4a003c02f80611c3a0b942278df680c321c402180131d4a018473c800f00be0784750852b00ba05cc283850927363a5c31183651362159c746915f0f6a377c72f833522c2009c14141e19c3a0b946fb84590ad101860f081290572003c02f93b500c10786009814d809e37da030c44d11ad004e009806102330b44117409b802a4672030c01305a2017473989b105c6018409c82331d8a4fdc3df872922b60dfc0da8de680c3004c4d882e300ba0b4402182331d8a456c32c8de68027003c02f8043089e004a027c00f089e017a021c00f089a017a009c0131c7a0b8c6f5401385be0b8470a400f809e115402780431ce601744628453087e026c00780131c4238ac71e862307c1004e007809b009e10fc22980431ce60174462817304c64c7c7628eb30d1e188c030859a801f026c0278453008639cc02e88c5002605bc70e8e8d263e0964132800f0e72371a04dc043009e39cc009816f05a2026c70e8ea505b6046473c409b8026013c22980431ce60174462817306460c9c2cd88390f7a0dc471082e11d890186021804f1ce601744628839106e1ef4417837126aa3b12027c01302de0534027809b0086115c21d81e11d8a0b8c03041e1802605bc28280430df6053435185090936078402793ab08ae026c0bd805d0a9a4fdc01e86290c9e19e43784061802605bc28280430df6053435185090936013c21d81e12756115c04d817b00ba3b146e58e7d0a961a3c290862500c10786009816f029a013c9d5842100861bec351809b00ba242417d88c503ca036c3478e3d08764c7c762414d8026010c22b809b02f601740b9813904ba11440a683190642368c0f0867903f2388401d8cec83f3010c02e854d27ee4c7c3db92e51c450786021805d1b964cec6df414d88a2026c021805d02720974009845702f6368c0a68e211b96153c73186790ed238b4754414d9b46053404d804300ba04e412e801308ae05ec2a693f7263e1ed46df91210cf23824711414d88a2026c021805d0272097422b801302e60b7c1938e211b424fda04dc14d0086115c02e809b1d1a4fdc3db883502e615340f085990f7245940fb86fb027208dc1898da31c3a53dc98f82d105b239e431a82c9066a3a8472f85d908890786021805d029a04e412c83de829b010c22b805d01363a349fb87bb105e004c0b7804f1d4a4eac73c82dd0c4a2204750409b802605bc02183150a0a142437d83d68027026c228814d03f2010c02e809b0272096414b91531cf2153c283850927363a5c08692e70df607dc11b83130c6a0b4416483351cbe0d9401d81e11b8e082474693f30cf21ed43df8e8f22421dcc0319393044a09c40094297829a1bec0fb8043013604e411b831300ba07e42a7820902e6115c22e844922263a3474b8e7906be4fcc718862d0f6a38fc749414d8086026c76a86fb03ee010c04d8139046e0c4c02e81f904b2153c73182df25ce1dc408387430c661f0431a85f08137010c02e81f90a9e131c04d829704c6053409482df22a6117c98f88bc829b0a5c0fc81e10086115c0a682d105c20b4c6f389171d150536021805d03f20a5c131809b0df61a8c2a785050a0e4c7c762868f01b605240a68aad1646132c59442978136010c02e81f90a9e07847468dc71d4a00fc9f987bf0ee60a5c22b837d1cf24c4412c800f031e1ce21bec18f12750a5e021805d03f2153c04d8e8d27e61efc3a2803f098e04a43b6845f275639e204dc31506f6026c18a837b00861bf4282850b0c361a0204dc0430df61a8c0fc81e100ba371c6f382e10d1e036c04d814923cd07e60f08043062a07dc28285090df607e414b8e7306fa372c0c883d786f61144a32437d86fa368c14b437d80860a5c4d88e7303f2017426381f70df646f4746845f1d8a4eac17183111cfa18941be88570f2e4ffc17f83f4852f07e40218e2108a223420fcc1f9007a010c4d8805d0a9a0a5c1b841f9808601742a683790f7620bc0fc87ef101204e422a83d690133874021805d0a0a1bec28386a31c7a1a3c4768d451a96132488747ef808601742a683790f7e1d141b781e1098e07dc37d8e7313621fbc007813908be1db49d58dc5062248023f7c043136239cc02e854d06f21efc3a2836f098e141428486fb1b461a8c22f849b2756479c788876d0de239e23b6c10b026a0b5416e8ea483f3010c02e854d06f207840fc8e73136218a46d1804300ba15340f08315098e4afc9d5864f0cf21bc47528e790def0b7490646f18f6e20d43da912102e609742cd868f1d163b7417f8e088c9f010c02e8dc71bce371434788108c53010c4d88e73062a131c09c92bf092614844048dc68a4307dc37d80431ce6131c18a8139257e4eac188805d07eb480400741f9808601742a68379052e04a40fc83d79c3a07846df804300ba15341bc87b7106a1efc3a287b5224205cc12e859b0d1e19e471e8e23087a382418d8932852f38743db8835008601742a6817308ae07e412e859b0d1e115471e41f99c3a1eec417804300ba04e471e868f11da247a0f0c043062a07844d881f906f60a5c710803907ad0a5e0218297062a07e41bd81e108ae00dc1eb83f500b24b246cf43f58b7e04e402d92c91d890f5e021805d052e099c0b9885b27e21ffc96287bf0d1e) (q (ReplayFast.packedGroup 6 0x4e20c8061021a026409c850b026e0174a08803d06be004c007805f0a0a142428380431de236e476e83f306e6243c3da83bd1a5e34b468f8d3113221194279828f111234da030c50b026e0174a088099007a003c02f81c106ea1ed4387841900c2110c7668ee11a7a4fac72740618832026401e81c106ea1ed409c8ef11e0205e403041c18272003c02f8f1908863bf20bcc10b0272142c09b805d28223b741f980130e1e1e5c89d8d3d0016396c0bc82be8017148c28e800a82f30bf43534139827202642ab805d026e004c28285090c46486c1de88052a1104e609c88db0132155c01e83790f7620bc3df87450f6a1e5c02e858f04e204dc03c80130a0a14242838625036a042c2769381103e0b04a84865506b207f4380862b229e1d246c841398132155c01e83790f6a44ec285813700ba50440bc8139041a16f40e084190a12141c46f931911720fcc49241c18132155c01e83790f7620bc3da879700ba163c138835f002618940da810b2702542432a87650e0208fc43b41398132155c01e83790f7620bc3df87450f6a1e5c009800f027218940da810b103e0b0432a81fd24cd04e60bc80990aae00f41bc87b922ca04dc02e801302724efc46f85bb0382176c90886070d1a0ef42d9400b8792002c1c741c182f202642ab803d06f2003c02f81d102721edc3ed87bf0ee6026400981c101521764285813700ba504403c93bf11be010405985e311ba03ec1fa41c180ba464446741798132155c01e83790f7620bc3df87450f6a1f9402e858f04e204dc03c8013021a188c8ae951524360704a39950903fa1b248a741738a46195209cc2971cd5017620c8099007a01745cd87b7106a1eec41787bf0e8a1ed43f2854d02e604dc03c8013001e017c0bc8eed0c22165c1c381391de21a3c21c8ee1021a188c8ae84292a2a486ca3981fd0f2a055c917438780ba05e4138825d1d2505e602e8271026e10b41c3817904b219e4711442d813200f402e8b9b0f6a44ec387817304e2004c21686110b2a110469e83f302720e3c78c800b2a12148c1e44441826e19e476c442d870e463c02e8179041602642a68173007a2e6c3db88350b2e1ee48b2835f026e14a42b293cf1db23b742dd823b0bb50e1e04c803d00ba2e6c3df87450f6a1c3c0b98137002634f41f98e53071e395c453427184e21ecc04c4271870e10b41c387b7106a09c404c805d02e615342cc86111c72017409b80450c2208c42b28f18885b04dc9fa8271008638f21c3c13708924fd42248271088210b471c88e104e223b404c85570f6a0d7c09b85090a160ef46028c0712020e1c3b244498f6e20d4220842d013201740b991d3269a1a3c75044418cf204da216c0990aae1edc41a82711c4610b402e8173268d10b69fa813684e3117404c41f99aba29f42088d72813307e409b86791d521064757827100863b1445f800f00be3b042a8842d0082041404c801f03a24fe2216c5bb07e604dc37e850b077a017430d81730c2226e43af87c90faa002c1e441f78a6a14b42d7414d8af21d9209bc441026e004c0fc8dcb2a761104224805d03f2372c21681370086379c2ac814d002607dc37d82551b82378c1bc87bf0ee602a41438dc301660a6c8ec91ad04f91176009953a889310b422080431bce04dc0a6801302e61a3c1318cec885b110409b800f00be00fc21644418086053409b82610026003c02f844f089654ec6fd8ec502f6053409b8261002654ec007805f0ab24b241bb800d1192016c973805d0b7e19dc22c8dfc826f04dc007805f0882113c6f54441826e36fc0a68013001e017c0bd80431c7a112c21c8e212a5638aa216c44b1b951066007852500bd0fd61f9841a87c31dac41a934286ff14b42d6431587da4f9a0a6c1f7029a04a40c8837f001e017c226831486ff05346e381371c3a004c1bf81f91d1a54ec04081f91d1a00dc0218ea525661edc3ed87bb105e1efc3a287b50fca004c982855b001e017c21c8e971d420434311915d085254542ec95090e024aac20f43df84ca54ea1bfc03700260dfc74683df0e4a1d041f0933f1d2d0f86007844100bd0f7e01b81e11c8a4c9413283b700b90dfe009800f00be156c90d8e9708864eac75281b51cf10dde01b82571acd04de09b800f0872017a0dac5570ded04de0da8e97008606d475286231b8e004c007805f09f6112c2278e8d1bee24442ab8963005e04343da87bf0f760ddc89087e50e8a20bc0bb842d28e604dc32a81990e020dfc1c28e4506da169c12f805919ce4a7c3fd933501ba1cea1bfc00f00be004c02181b51d4a188c2258e8d0aae0dfc6e38315089e244401787bb105e19546fb810d0f7e1d1409b87b50fca10b44b18701033251cc339837702e205dc3db87db1d1e0efc6d8800f09f6163c34c886b103a07b428880fd07f6106218acea50026003c02f85050a1210e4227849b1d2e37dc225868d0c46542474641b5808606d437d91910d4506d61ef800f00be112c18a837f0086464402e89b104ce06d456287290d1e1efc9f88ec487bf0c540bd919113610c560218de723220174739868f0086379c007805f089610e44888dd70c460c521ebc2eb045d0dfe007805f089e479a1bec6231bbd0c560098dcb12c6379a14bd3ab1cb90886311822084e30d7c1b08ea883f3003c225805e83c300dc02c82570111) (ReplayFast.packedGroup 6 0x84c18649d58e1a4cc24e9c44f032127461db845e8863126c21892a6913f52b444f49cf899e34aa0eeccc31a52341469581dd19e524ce34489328d3b494434e46858d0a013a4e6c97907d6117a06fc19701bd272e024933892af09344ab824a93930ce416449c78a4646724e2c5a509311bc63788498938703040638030937f133c65049bda8960efa4ddc6b3009d26e6412861a936f123c5e049b58c3617dc2fc801c9367177c94091f89363524c30d49af912a0c4a4d6cf4d04aa3ce22eec5532a9a17724d4d0cf260a41024d3d53d134a154c2ee8845908a1ef443392e31e6d26968058f709343535c4d049a3822a09324d0d06b0d110186299853b0d1601824cfc1c70fa1266622e88e486c70d8c714495d8c3645c49ef43f5809e0fd4331895c932b41d412f8f708c571f4444a88e086cf0d9c3158b810996351a4c9cc111816133c59d4991835612fa4c7d583075112e625c845e93170d0409082ce8b2f15cc2cb49899ef24384132903c930f1c148ee49858f1a08e4576495f9806257c65345978a9a165a396c0470e5925c6671849a8eeb15cc3ba929e92df25c4143896e930700fc2b98259100925f62a7897c930311441df497d806e25f23f7c25f0fdd25fe17792d68137470c89285290135165e930859692fb09948f0497b817a06ac1f347cd806a1f32318c63106e925e61f493e692ef409c088903a92eb47cc0884973809a0dec06b447788ee19144a84971820a3cc24b7c1051e9104ee69e83f3027525ae2e1896a92db154c367954e92d702ac1f993411a79258e7ad82871e71258679d82871eb9257e11c8cf292bb1724360495b8b9609fa042c039258602124acc4990d0607eca5a49578a524caa4aacbe3158e0c9c622495385d60c424a8c57f0d15253e1f98d36929b02ac2e183a09297080c504494988324b624a3c329064228524a2c4c92945250e341831092830ef462d493fa5b2062c20c493d895a246436c828e92730cd4164853b276d1a1e1c386869267173c24c493197fa1aac61f49278e0e1a62492c7090e0236a2491c0c90186226248fc5570ab6540c83249198aba0e1c33645858092161248bcd7d099e13245d049118ab64cd23ebc04f00c21f5a0a1c14300611ae635c83429203560c06b48bd8de6240205bc8bd016d242e19f84b31a7524266ce84cd174d241608f8436914b030445249018b9e1a0a47fc11d0da923f635f944c83370104a2d819a91f7106406b48bf803e22fa236c12f08d923e61e9877891ef192c5eb447988f2100402148ed86f60efa472c00f074d2386291824a91bf1b6c02748dd8de60ce418848dba086409c16e8fa891b30d441a491252386005c9e848d7818e21c2462c34b1189232682088c91fbd23569ac94ae91a3045412848cfa06e0fcc81c417980be05e23ebc6b909311a163eb868509311a1e1fa845e8d071a1c3418498805b0a34016827b0676151402148cb8b92013a464c2d92169196e32d82fa918b14ac9db48bf804e05b245ec33b008522e648c8f14916f18f4360447980e611e245ac18b0085229e23a83be9117065c09648898162033a17cc0430c8a0be2438c25111421914021485b89022de241bc6f30d45207e23f927680171c3c89d800b0ec9204605985cd23ae00241f3413b8276106a404c10d22a920162a693968fdf01642b99348831b063402147d58832034a3e9c8a100851f4608080428f830194a4746f786f61bda06cc0d90db91c963928a2a8edb0e3425e47258e4a31aa3b3c337035d1c962088c6e8dff156401d93988dfb114c21d8fd88df71b3c28d46f7891a299a2f8c6750be11bc68c983e68dab07ec16546a78c3252ea1ddc105077519e62e483e68cef12e40f943bb8776011c160d45b058119562088c048c9f29c469b8411116d19362dd83630aa2188c8b9916e8c6f1acc0d742e985d2013a293c5510b760d8c24f86230ece149c3e89131120918ce06180308c5f3324662840f198d18b614390368c57133c2648b7a8c5333648da8ca288f311e492c45f184720c7c8a345df82be010a14ac5ed052916fe6068a1718160e2c675421f8906087a2b3c4df034103be07782ac8a4b0a6c3f3452380e201b4021452183e2468488885ff0815142e20789f08a130b749ff4507903e470401745058cfe1a8a27dc6ab082d13b663494511a4d119e61184c91855003e00788b488cb003c92e419b801e066a22ec00f08cd0da6007836888af003c96d4117801e045a224c00f1909110e00785de816f003c05b4441801e1f4a216c00f2795106600794d287eb003c31b4387801e18ba17cc00f22150b0600792268557003cabc4189801e062214bc00f27ad0a3e00793e884e3003c8e341fb801e47220e0c00f2255047e007811e82f3003c36a4139801e4922033c00f00cd04de00782aa822b003c8f14099801e1932030c00f2315017e007811480bb003c445404f801e1bfa021c00f03f5004e0078637282d003e20c800f009e02642ad8013026e142c22b8e01282237f49f983f30f6a1c3c89d8d3d263237b46f28df0801f004c04c800f0aa6155c70882f91c71003e009800f00be010c22784568087142c09b94110832026402180692322388c713837107e61ed489d93190f463862021c50b026e504402e80432322388a02ed1911c2d010e20c91910132389c1b891751a79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc6ff87e7066a18a410d8fcb2012233c25246298c52036a6ffd53d056a006c30380251bd622f469d82871bfb174c4bbc96d207918a6380869910c61e3413687e707de131c31487010d3221ac40e880116ce2a8206fc53b056a006c2268455244a10f4168834f068a0bbc4bb89df27a603541f78dd50b8a0f54186866f02a637e46fd8423187a2f344988bfd168a3094380835b01bd37ee865953b2079108e26784229bf328946158411187d25de15a801b2a7a26946c0837501aa4b543da83ef1bd61e5c6ea828705fa25da6fbd53d134a147e2a9851f06e937d68668f7104ca40d26f9c65d0cce12626f8cf7d20fe097c8734def8aaa4d3c1144ded9efe0b947904223934e088a5cbcb9705c20b5c79a4b979ede0b4c7a349a9972e2aca0edd56103b521166f5953d134a16f42ee4223935217741114517aa7a269428b8553108937ae80d906704ae3d624c7d117048e05ac4c786449bcf00846cf4de58cca49526f1cc0d0bb230426f0c115138d377e2fd82b52b0649926eec3cf177d2ece5e28bb306362ec26ebc3c3009d375624c839992a2171203bc39900ed23962c088e498cb18642ce88e508161c92366c0390d9a0de218bc325062e31926e9c04f051e18126e8c9611b623cc479e896b1e65373e5e08b33178e222c5da4ad195aa2b4456b4dcd98fe0ca45674dcb881603d49224633819218ca565cc8b15b20c7c56547af861e1ebc1864dc58c0637126e1cdc3156d33ee18e832919f5371e94883291b79371607b82ac8cab285c32a8c0a9b872f9c1908c0e9b831f749d98581074e4e3c2d8946f2b0615749328928958b2b045628a9d1b2a2afa6dfcd711ee63dd44b58f4a9b7b279c5818411160136ee14d8345054d2bc618f8af093bf2b044ef84111575276e130825b2016403c7d1810d13b536e61f780b50cf136de0408a789b6b195c9324b1b93ea2c6c5944db184aa0a1c7a44995932a433205dc29b01752c1e578831f160d36862ec921088bb013c22e868a9b3f007c0d7852292530bec47482cf0032009c08e87d1019d1a0e341830e801b00344944d899b123d026c8d4b523b136366c48f4104aa3d426c4c26104b640426c1c54d0aa6439a6c0c039007a3c826becfdd219a43a40da90b29aeb2c442ec8b149ae715742d64d71a1323d6412f90669adf2c142ec8b08854f0f0c98594c1054e013c18580b69adb04841674d6b835e003a6b4c0b301ad359e2ec8d4c9abf0d9c8704657816a0fba328c6570a321942576caed01e515be2b780049abb15848fa4d5b8bb21c0c459414f92521efc006932c8287053c0a14b1b88222c6a6acc2b12895206e1588ada80bb040402e46e78bb2081438484cf0e464ab44c3881b0d1e1b9ca794d57987a0c9c5604b97972e2b1418d8ab4972f0c9c5cb4d4b8166351614f94ca9a831ef49fd4d3baa62410a697c2551e3934b60b182729a53148c9224ceda48a00843974cbb997633b418b832315e131e615a8a4495c331e40f28b07064a2b8268fcd1f050e095c3ae90669a3f1d7401248cb9196079456c8325159131e663c8c0e9a1b3de43678f7c9a0716042d74ced956e0c645f34ceb99d60c8c18b8aca99d72ac418c8bb2997732ec570831d17a9339609082cc95eb512460d490583ca0c9457a44038b8a0f8c25b8403008513e661e8415144504c627c890508bd0236098808d05b20b948464cd9820a0272667cccf074d335ea9c812f14352a6654c8cd7152a104c6c44cd7881e10545424cd199a2411238ec71d0b2a1dec434892695cb2ba42078ae499a343bc16d90b8999f46ec22e4ccd8c065392665c39507a2126242ac50b082a215265ac1c700853296090927c97a714a490b4ab381b62b7c06d8bd306422aca651c2cd297210b254cca991b5210446c64c8ba8460c746324c85850e4c12640c31d1a0531ee3958ab8811b02348124adf86522b7a63ccbd5064e2ada5f8cfdd207e0b648594121824204740214af5862e2bd25cbc1e506322fc2465cbc528622ac22e2c5c5119529ce5398b9698ef112c1f2843b0981308e447838a94e729cc53d84111ab52926a33957d1492103c527401d803a524a4f5cbdd17b2103c5ef42ab85562342285c9f30a1627aa56fc31f15bd305e4f48b11082a2c3a523ccd3148e10546684c15956e302c59d8c110a7a2fd2603cc1117ea302c27d8b3a97d314cc29585ae972f29e46ac84131ae10d7663e835d18f52df68ba84a4955f53d4692437f8a6a0dfa50dcaaf16f922a65cb8a0b08222e92179ca1b182a286c45482f297c3223c2054b9b8dea102a5c7c4151781286660d8a19082a30625c3cc031a5216546934b8397162e0c2078b8897032e2c2ca8b8c96f746ec08a49178a1a245a5b6d4bf189d141e01e8506888b155422249c98c7a2722492c70712492d9e1009158858b058c162498b8c7a262a3d7c0730f5d2d8e15a801a9647162c027473586561cd2087c1ff021d2c7e18f957a961b07945b646d78e021b5a577c25f288d2236a56888c95db1024a254aad88222c2a53bd3ed183128b605780f8942b31ec516841118ed276e80a95071f4524ce15a801b1265088e111903491d31e7417d4017802e23a247bcc1d11ee307a236c46d1985276618c8be888db34ac6948b7715fe348c0fe846c8f33065c9414111a6da1e6408849d7862252b432249439286) (ReplayFast.packedGroup 6 0x36f40e98025058a546cac280812a750a660308619056a006c34f82e90532168c2ce804f071a026435083552832074431e936109021a1c93b463d8d3e0ad400d83ef0b8a1a1c44d429980c20d3c30c869f009e0ad4350919109020a6431e82fb25b222fc20c4299856a03548c8861900361a7c17486a1113624a42e2844f07dd037e56a8ad9153e3654569406181be464414c8061093651bc6e182b522e2371a180c5bd22450a6606f822d0532018415a82b1069e22e430d9171078a4ecc9ee80b51b7a1c9432a8dbf1ae20d140408a3d04de296214cd19101bf0184180874f01be018415a849b28de039432a834f28de1f74ab78619056a006c6ef83451b8224a42ae843d053201423a7c61901be018415a953d061255bc24d846128de03941a782b11e2a1d3c1a28dc10aa60dc43da870f0f3e36c44b091831e611e7e3cf808115e247ba3cfca6f128e279a3a7cc8b15991696a9f90e681bf037c03083019e860ad48b8865481bf0184ab782b11e2a126ca3786190b1e0ad406f8bb7004a0b1401c85a5127a506424d8461156e302c6078be717aa0dcc9e987090cea055429b88770f6a200443588630e1e131c3a7879f2306117c0c0830108de0b6481b45a5aade0ac478a82c5004a00e430382d1069e0d14a9d9041203616f42d2851f1816222c5fa40df88c20ad4a9e89a51bd616f42a980df004a0a1c43390090f6a1c3c3f29183206e1604a1d846f095a106481d904325b24c5c7d440df856a181c40380df22451cae1ed80308ddf306460f8b3d0e922fda314cb4906422cda2eecf6504ce096c83645a5966a09bc59c4517a1d2420412f8f7e88931cac63d8ae3064a2c4a110d09b21b2170c86b90e7219e41fc7ef90eb21be0d84105822087bb10d49f1406180c211fc1ee81c70c360efc007882487bb0ad406a93b3137223b21eac1ff13e1044e103820113b901868c8806081cb26a44828ab280c311fc1d885a50b3e186415a801b00c2259c202958303ea174c96c8687093237541e8830d01aa4d841a3834f0859018637782b100c21864303811301ca232c168834f068a373ca9e83090bba4c142de900704b63cca184d00b1359044e030859f056a006c44e835106a609c406a84f323e20fbc6f983d50a2e2b141ee83271aae288c087c411185103962d2859f056a03940878a7703ca2592087c2b50b3e16940729419123211fc00d810f03a2071c06283ef257e1a1c37883d5273618a2087c2b500360d543eb810f13be25544d483dd12b222f46ab832707aa25aa087d3b306aa079428b8b1b287a23f41928adf06121122072c47f02260ad400d82d1069e0d1406a93b3145a24cc2e980b525b2033c343801909320f5400981af257e11243208153021e277c6fc93d312122f3449880e49213108c4d380e70d522d0a087c9770652043c6c78a9b082236aa087c10f12d624224edc4cd1b3925dea9e89db154e36c47a0493385a20ad400d83ef098e10e4227844d09be0bec15c81fb02420b3c49988bd0d4a0c4c0a9897713be37e49e98a13179a03965fe8b45184a065c0724a13848220543d289a71686463459c49a797f604b24bbd53d2a06258c194810f175e363c68e8cb903fa345c072410f92d632dc5d38a9306b6345c087496b8e0a2a349558a0d08222e624b1d53d13b636c478d896324363cfa377c61907620ac43f3840500c20ad4377496593d22ab458746ef8fce0f0c96a8349068a0d1c19d93330a2e277c4aa83dd1aae0c9c3828b490d734aac61b451783ca2c6c1928ae71542365457444e79b9a2ee2030d19100c1037e01f8f3680c30184303847f01be1b0c1a883530a2e2ec45998bc517822ac45de812f23a1037e23f80610b1e0ad406f8bc517822ac45088bc7177a19cc208880117722eec26384c91bba0fba06fc0610562181ca9e89a70b6e16f478a8dea80c30ac42cf8619056a006c030889d056a037ca0e86dc81bf0d241a983510d860ad400d860708aa37cc32e85b701be16dc15a860725aa03549d98025058a173c01c837307a21ee4516916519ca0f7437088c887bb2f645ee84111425037e4d28d811bed018615883b10b4a167c30c82b50036018424c861d070e037c1ee81d1039a1a1a1eec38703f60ac41ee896703e2482c35c83551bbe0bea1eec2b51e2a0354046940d016a4b64343408d858a074c1f7953b089e2324143808c81bf54f44d2950306be3c541b88deb0f7a083414385bd0ebe40dc2bc900880c311fc1d885a50b3e0ad400d853b00c2259c1ee840503ea37541e883d9061a272ca0f939b01aa0d3c912845e80c314ec23f83b10b4a167c2c782b50036037c4bb8061068e0d3ca0c81d108be44e453b84e707de18a621b927d1ba9018623f89770b6e0ad4303806106aa0b4496a82c52a76410c8208dfd03a50b16a7f90ce83a740dc80d900912d640e2030c47f12ee14ec15a801b068a018416287d70cde074c45e80d52832174c1ea927683a70d144ef8335061a054c3f380d528320fbc26381d30c522f8a0e9c1d311923f2c37789652a06016c99a8b4508222cfa4bbc5b70c0e54f44d2950306e21ed43dc870f22ca176c6ff834703a24b540128deb1a760a1c4bb4dff934a54f430385b7056a03546ff92d5004a37ac69d828712da40dc804903d12d60fac81c4dff856a03544d285b700360d1403087d72832)) (q (ReplayFast.packedGroup 6 0x316c2418161056a2ab41a88aa10422012c9798923027a02d411885290a5a50ec09893330dea10145574aad845a2a8624a8493056a16cc8f582af11c23d0c6018903124527f64fe91a919a12a3615a85b294d72de41568dc529b91c5e2ab871682c3058406080cb018e05142499151020a51d20b0c10502c124768fc891d128518fe410943c82c329ac0b0815d03ea0ad49f78493091e114c31f895b12462aba535c45303212966a6189908d7706848eb82830d7612f24dacb5f1369128e3a587f52282128c2d34a3d978e133c5e043d583fa0f5251ac89d2ab128b66da80d48f63044c3d84a138a9a0dc2500c6ab130d27f67a08f9d05b63db24efd27f1af5276e2678a7e911b0eac2034249849222324e9c24d0b0e46ec59148f191e229e2261c6f5098527361678f9904c63d024dec39517c126e61df944b00c10a5e14b88c6915b03d492b45c78a1a22b21eec4e307b90aa62e382a89357006c15a89aa933b006c15a899c90e307bc4e9464f842621c227fc64f14c9129e27f84a68f930d843e4423b86be08ea315c2130c550be610982f8936b326c64884cd16b126a64178650927b24f45d38baf09922e8a4bbc397129122a651a84d5a8861354519482586522a9a314c629153918de4548637082a22a4412863682973514027414182960504018493d927a133c2658da492d730f45f6832115810d0630180f70681044e102811285530aa4a504967937a3d0a4b2c121058d1e7e2ca879e92c7469407982ac8c7f1de42038601074d049631f812512b91f5e3eb8cc892131024a25890892bb03c4447c88f0ef111ae33981571c9a11aa4adc09512051d3e00c94388dc71d3c371904b0a96411a4a4c0f1081523e601880f111f115be6f3919c8a6f19cc3cf42f18cea056423582f10a6d02262b78088928f10542088d1090a70204429493f96d227f420a8b6a927b276c6d54933988a30f42678b48926344e422f4929807200f478d4909880e101407a952086830d040f98042920b122c2d948e59aa235342078d36917b285c60684151815142e2858b1708262c9a415c5ed105522b649287050e1636b2302c605009d03c607888ac916b4434693489b9aca35546b1484582421102412c40f14091f762f685eb17951f5e5228415198d181608a86048f9b3dac838825720511e7e383940b124d0d06021834119c91d3e37185590a9e43ca378cb7b23391a160d284be8caf0934470898b0229048e091954285930b24a5c84568c6f22a45048413172917e637986f90d090b2e09082ca8a2f4a5488b8dc4898b05140c843178b92466a184c24d022a1ad4126824b11c2045400f80210c6d0b3e130826720b509fe12e82671ea1077600c802727a208c2046c38d09890186046849500c102360468353011a01840a2874f04fe0ad400d8061011a064439b956703b909fe1a7808c8443333c00f80211ad5027e9298a52811b023415a926501aa027c32b408d80c2027c04691eb056a035400d955927160fbc8b8861b016a25742e285f9078a1304378843d0ad1027e030809f00920ad44449265015e22d204fc2b5283e027c030808d056a0fac62d81cf09264e2c677848f09be4a44110831f16de33dc6ca8cf484432cec6058d951811027e030848f056a023403082b10c3652ac8f583eb18b6073caac849319ba26640b786070872113411092912636056c7a189951ae2145c11682eb06be360c6c0851f06f235f4321809f0f69056e15a8654811b01842478061056a1e7c3a7808d00c20ac430c82b504fe24f449f84830fba2544ab78f15062e08bc0b7801b032247ac62d815b11ca102c32a8a650e6e0b3c1aa8309231210da184c309064a4a4213fc74f2ade023403082b10c320ad41a7834504fe0b443ee816f232237040a48c5b1252102c21e87250caa0c26a9e83090aa6258a18bcbb3062e036c18f8c4a811b018415a808d0f3f559c0af8948811b02343a780610c320ad4241879f01aa0d4c0eec34703b91e7e0a491eb18b623942058a64811b1d3c3ee80610c320ad4046835106a624f4167c4d109e6120c1f780b5019e499400c84371399023630c82cf12321d3c3ee8061056a006c241895104e2272404681450e6e0642046c061056218646eb827109060ad4303835523120cfc472808d0be7062c2f9408d890608bc62d8013139a02344228bb6811b074c012808d04ae546a2f9c41924c90b3e3a7956f00c20ac41a2827f069e0b443ee816f0c0e120c0a48951032209c40ad86c1059e137c8c883ef0be612d43208c07134a54f44228d1f0aa640ec90d8fa88e9f124c030468f8d1e152c3e645f78c3617dc2fc801c8e5f2b2ca1046e18916300a31ec2b501a9026621e881080c3018428982b5283e338c030c061013226c40308099056a006c4da453d9a6e29c42088d4c85332d644fc841116a5088e15a801b05d210b204cc0610b460ad400d859d0c321a7c027809905d21a842d482b112b6088c14c8d7f04e651bc4ac82b903f607bc0fa8163287616dc39785c517c20d3c1758c6500c2186415a801b0d3e0ba435085a90c0e36f460a953d0612540c1b887b922ca1b8429e80811ba114f65358a010a7a2962111c0610c320ad400d869f05d2013c158895b0b46167435085a9053235fc139895903f607d40b1943b0b6e1cbc2e28be105a20bac15a86070446) (ReplayFast.packedGroup 6 0x427a031c559006e0b841308226800f45f40454005800a05bc0318fd10f664314003814f1edd001600290330f664314042907304b215cc0038f6f03c21ca441d934b218d018e00290330f6643140429073123a001e86380052066056401d8fd1007e42ec000803300c6006c04290730f6643142b982590a9e18442cc88330e1e4484003828d0312025c85e8d3d071e42fc1f880b507d20344032852102f1025e03583af012d06260ac8005206600ec0c78fd082b3018c04290730f6643142b98005206609642a790c70c22166441d87730312212a031c1050f66431439690bd010a41cc03180fb0ae6001481982590a9e3dbc01b80872a1a1fbc75d87210e521854890883b250e4dec0ac831b03391cb649a872d217524d607d808520e60014819810512691cb604784530e5a00148198fd1010a41cc3d990c5123b153c7b78059123927f62c083ad0b5d24d6ac28f6e8f67021483989351ede0164002903304ae1ecc4fe90bb0ab654ec11e82d102de1d124fec4530f6524d649a87b2876b04141da955e923b4c8c85b4861820a0ed4020955e8f671ecc85d88611fa2001481990b705f60b7c1db8bd490c3021483980052066095c1dd8f6e8f6700148198fd100760214839855b06f21efc3b990b704aa398a0c4c04105a2001481990b70eee516c7e8941925b202bc0c4445980d2493a042c0850536423414684591ede431c0029033216e098401b8555050e16f411287690ee21dfc3de886104ee42fc05087b313963f4417d92c68f670014819803707d20dd485d4459810a01041508739020a516c0c643e18a9e09941f08840829f001481981cd0e8a0b4439f83df0ed242ec89d93ef08b2111c0a790bf2186430496c849f01420f2c8634745839a17ce02e9418810b42dc04290c5000a40cc3a28f6f04ca153ca2590bd00b64c8c7e881cd0be6114c85d83df266a0b4407d94188be7023c2f94745a30a1ce4969852902be24720a7c0052066073402e82d107be114c85d4085800a40cc43a8f6f218e02146dd908d216e0bec143826108a653dc85d4085800a40cc863924500e2160c1268515010a1b4c401908d050e0adc04788cb216d0216922806d00e20ad465a93b2800b08b4002808f056a431c85b9191020a43147b782670c222b0c0bd8812800b0b4417a8fd1000a012c06780af28b642dc8de9127217643140a78f6f02f6099c042414f831a05fa002c14f00960bd4a2d8fd1218e0b4485b81b10f6642fc1f490bb007a0dd43df8745000a05bc0bd84651edd1ece0a783c103a246f41f7414f869e0352042c035029e1eca006c00d010927e61f491508583010416049cda8de512c3f0462da12218b486b49b3a6c20b324ccca6b1b312626239899890c7157c49047f3906e1b72280cac90a0231643f98415081e289c6278c5110c616545d8486381da19cc384836d0d320e1443580cb293e207414c93c118a91fce34688ca8a030ad4513850d0822314462b8ac90e1245c415a8a270b1e4ee45d844a1868a06ba1bec36506f90a6614c8a9f09262d3a14ccb4f10c62d64250849116ba14045aa8299056a1fcca9a450196660ca44318b590e12128414c82b516b616542078500853327e4431829916b1256e226851290c7122c5a7450186da2d4c1c2838a89432d3c2458b5909422d6c2fd895b16a512865a7847f2a662d5428085e50bf6180c5ad8b4d06b6122c5ac870b082a2d444fc808f01da2a7c2488b5d166619cc2ca8329203220041b6886b10c60e143fc8827293e4adc2508b5692b70ad420889f8853310545ad8b4f0532124c54f4299969e0a6423f8b5485330ad414c8b5913f22ccc4ad8b5d0e124ee42c7917092b712445a7494992921c2c817494998761c1c61e49438b8a374a0a5d285029509e62de82789247432c982903c91eb0d146b6435786ae037447a478b85ba500a23ac4750f1503e66388a2b082a31ba032c06501f1247e57a8bb88b971b3c32893690e350176047805c8503172c14048e388a60efa446c08f056a335a443c0b324b521c69238f6284ff09fc882478b80e605b2388cd7b0bb235da374c08f056a35d2372c6cf2a291b8e10485710a4d19e60b284368c7f023c15a8ad08c730d8402d87108bf3134433c86dc8bc3168436e41f38dca1a4a081c26304c23e1205ec0bd020607ca0c5c5bd031514e629c85310b5d152e2f6878a8a7f22141624483923e46ba23dd37922ad0c46109807500610b3e84b903d050e438a13fd05b050e42aa0b0d3ef11190526a6c94ba828f1a842d9413f939a2622081c4bb07c9024e13f8f9904b64212048c5f908f5023e09f81030122024c0c6895b011d04fe24980910182031c0a2895b113104c62768f548123041424a82b511c604c40af80910a7e14c410b8942827b03ec2df409182c204c40af84190906221c0a4813f028e024411685df0a9601d422a86e310e2124c247816f056a03ec31f8d9f06920cdc1b383110df225242f0813d059e2e5c31745e18dc626244fe8dfa8a9747e467786391365120eab38130867f1ba419f90f30aa243c219fc5490a9643d20c5c5510bc2459c8af415d9bc62eda098c105026204fc0a4816102de0ad4249848f092a062c227845508322e4c2d986e301f60abc3e894cf0c7e06bc1a4833f06ce268ca96813d93fa2f52098c105091e124c0c8815d23d6))) (q (q (ReplayFast.packedGroup 6 0x3fa401f80391f6a000479741e180d63fa43908f2f23221c7c7da404580d63fa4005824f03c2400c1d885810c1e55047da94f71fc240140358fe91f6a54ec143804483c340140358fe90aa6093c3768f2f10ce1edc41a87b50f2e07841018fb51f76445c17e80b5009608b418882d12286204c0838267057e14749a5424f9fde194c7da900500d63fa42a986ed1e5e219c3db88350f7e1ca43da870f00724644801824f26a1194e3768f2f200a01ac7f482a929ee0a1c7e286530a4a3eea38fc2a929ed022e0358fe90e423cbc02d91911f6a022c7f0460f8e423cbc00582a90b5e15847da420380b200e42a993f104be15cc3da8997266a08f43ff91210c1e080ca5b929e8a9f4e4c38f8866875b158449042a984c23f820f0d00500d63fa413281e129ee0a1c2928fc480d701ac1db806b0abe002c154806b00160eb47f983f3062a40147ff843b1ff24f243e787c31a7a153a1d6c3e90759153e4318fba875b4f9c03542a99a063fba035c3ad05523cbc0239003200a18442a791e51fe6002c03587c10c2b3a1c7f7454fa0060eb4802861100160fa469343ad855200b479742a9a00618541549003237a3ed40f0878520090aa680187a3001609945e1425d85a60cd4002400b875a3ed41548fe900163cbc01c825d0c0e46448018805132e15c47dd8d591fdd0eb60058f2f05523fa401c900506ea1efc3b9855304ba08943c2879a85531e8c15a854f1f8a0134a0483ed0166401412e83e91fe616ec0058f2f0c0e387c94286dd019e44b4a2d8fff24821e140f0900304e20eb47f7829507e60aa21d6c3ad13111e8e8de8fb48a9f097480285bd00163cbc30391bd0f463ed212ec25d2006002c7978fe104c246447da425d80163cbc127c26504ce3ed48a1822c80170ad4390800120063ed4127806b00d23fbc7dd825d04b2002a127c24f056a153c0058fe88a9f093c02080011f6a00fc39090030c0e20144c1856b1f7600b471b918484bb00047da8fe90e42400c2a78607049e09749a1424f8e42400c000824f1f691e8e1438e1e8f370dbc0304785850e02147e2472d80d24792376c02d200a1bb422c8fba8ddb1c84801861100023ed412c89831fd20414005c721200600047da854f04121cb43768fef06c215c41f490051fe616ec9a683f3001620ca3bbd13b26311cb6475802d805a0ee47f4402d805a401212ec8390f7a4b8a022c2d31f8a4e34002402d86de01140008fb5050e3f1405993f903a2010408280d3005a0fba022c0011f6a1c848018045049f098c7f04045800253dc7da40018e42400c8028611008a46f47f4810500020adc14688ef0a520844390900304ba3eec1278fe084bb01a43e587391046010c4508888849f09744e04001a2b6450c3968001200a1c8480185490c0e456c409824f0eee3eec12e82ff28691dde477852922b6480439c88230eed093e02287212006456c108824e8e5b0114390900322b60ad4108914328b61cb4127c5710ae63fbc7dd806b2896093c88b898f0eef4e2c4a9472da37a3fa439090030c0e23bc294880504ba3eec03487cb031a1ce2390c72127ea3ed2390c8610e420fc41dd8fe90ab600fc7f7929510ea0de45be8fba805b0a1c7e285cd0fce475c0cd8041241600b2390d00507763fa4a088fef0ca63eec1de84588ca73f8401f855b06f21ed4890825529ee54ec704828705a20b4c17e8fc512720012121c041060507867dd825f0ae60164802934b106620e441d91210e4e1dcc12181e10e7e0c647f046158c2240122cdc2d3000913a6274849a8b331aa4264898680df2de46e2806f14d51406229844f09ef0734516409182ca0242233c9171b350f7e15886f0875f03cc187438f8a52467219ed1f50da61a0a190c33d158e2fcc1908c44867b0cf46408b30867b0ca418f8af68637023c15a8d6f15990aa62338c24852b1014154840683bf1894813419d8c2240fa0c7c2d11b5d0626175915a82f3036c62b850118a5056633f879b067a0cd46cb40b78e061764355826f016d053e2078d8e81a317b42ec81e8816f077c131825d05161e1414a409783fa4c3a045c2611221021614d87a300da01c405b4063899e261a02fd15f05c626a43dd4007810a001c80e805f17263f0202fc05f213e001c80e8da3045a424c85382eb02f606d4845405f800e46f480e400780be427c00390a3076e001c851806320d2017c84f82b510c5001e849808b1f82017c84f806320d203ec04b80071ebd025e034804707724792045c05f08a6427a02fc0972146022c7af855b00c641a404780fb0202424c484826101a205ec7e0805f029e45fc02a805b23b642820a7c2d116c9025e0458f5f0202025c7e080fb000e424a068c0fb2351001e132877702f6001a04bc08b1ebe09942ad806320d203ec02f8097284e428204bc0490426023c03a83111386030c46a82d107bd022e0319069011e1ce2031c10500c5021e2ae933680c73d7c01b805901f6095c11b808b2146021c3909121011e0ad48498063214e157404b85ad0ad6090c17e80e505a2542c85240978116428c11b80630d42429a045c257006e016407d85730a9e543404387210e52448441d929f0b360c6c8494085820a3d7a041c623021a1d044179515026a194c380817b06d901962d991fd00c1018e84980fb00c61dc4393906905c2020c7e0845309ee) (ReplayFast.packedGroup 6 0xcd40ba45c384320ebc000855906620b441328fdf0c2201147df833512724b5417e829b0eea3eda2c4d34507e61a6c3e240458b86099414380448567160415945799392533c3f64507849a238469c89a2875f0ebc3d38dec875f3cdc9f08f1a80eb163403a864e810f0ec404341cba2c60ea42c483ae838b0d3c2bc861906a624640728347056218f46ac8583138e1f840e581c50a0e144c4e8849a8c7b15e4072946f0c7a24ac349c3b700c118f615a849b013a078403045798c3216742bc82b500360ba42d1834f0b520ac42538223296a32ea111c619056a006c17484571a5a088a2bcc6190de6110a258c1c9018e030438f44af933e058c4e14151832e09bc0a8449783fa0c9ca48447992d21d821e6c63d079a2cf45c584af170a11e45018ddb082a2a8c24b8b8888f32e2c23c83cd095e2e14339868d167a2e04493886b0ff21c1c0478aa3256e169c210838516ee04142458b890f16200499384c7170604a41c594e30c024fbc1df8d7308bd11e65bb847909262a8a23cc479079912be23f8b76879b2e342488b7683e71c0c1e6886503e61a4c43d86eb29e50f36381884f10f20f3224bc49716ed11e61948b3c817f242425784b11bc101be204806f017e052c8eb833b08f109162bc8244894f093425389588d471a8c41b867f1345245e2b88f8891f30ad400d88f8922300dc79144eb89e613ac532451b8076146a0d1c62303451d0e1c689108a371bfc3b887430ed21f94172851b22ae13348ae491191e24f8c475ca0313b629e23d3c2df0f4d09f61de82b5058105d60ba842d004e09f409048dba2ce1112166c2cd0c6a0bbc94087d1023a4af209bc307026d0b361a4863505de0d4c1c482cc853b157414785ae822b04548ce427d853a09f246bc45100c12356183858b04a200842204175853e5302001c00302e916460018590836b000c0da48d180062c92070c00301c10d5e00183569123000c9684829800620a23b0c0030ec1209e00188268db31b64027488f826e378243ac52304a10b6e872903d05b642c2433d0e30c224382430c725056a421a425c55d070e1262099c2df02f604ca41dc68d23f9089601b8257044908ce17b823290730c2c03046e9820a1ba2409d4e30f3d1ba640980c1018e032c0808095011e0ad465a86451072449c1a783532a7a20ec67583230dd120ee5b68cd290733d0c416c34f045920ae1a780e49027030406380cb02020254a148cb50c8a0abc47045ad8aba1a842d64805aab21b72219c6f50fd21de20ffc1ff08651ffe1d883b70e2e0ef403047ed8a4623423f3c64b21d1150e81c903b093e40f2198c8db0662000416c800486630b6c2a14253832e0cc20bac17502f6094a2a0c5fb0a811006200818c8fa71acc14747cf85a60b7c7e647cb85be3f223d3c2e100011e86a259521071509262c582488f3f2abc15a8a648ceb19d43cf914d124d1e7e0fe948484471864111478b840a07f45c445458a8a1f4a3a6c607011e0fc424788a88e77332c4474295a52a1f9c14a47178bf64a546e547139b6e3062181c3e906051c3622880008da318444c146c9850e4d7a362c55f13f903ce23f80f28ca30a8c92246098bf6076c6d941f383e61b422fac3290f3d17be22d83cf0fd916e6193943e8b230d6c415456d8d9e19421bbc55506ed141e0f881a500250cce98a92e88523160c6c8420f8bde3eda0f6ca6706f629ca0dac3590cea2c920bbc2b5011e2b0a0aac35f00b62752070c17702e21642051c0030aa2189401a802f22be542436486c50f6a1edc28381b503fa1e5c3c581970a121894085820f007a0d7c07083330b7a1d9402b87170ada1d3202bc05701461c32070c67506b20554085820f007a0d7c3d487ad0f4e1e8443281ed105a1c4ca4080e10ada18242dc82910be9147e12f899682e705cc28f447b821a11ea2e5c5510b951c5e39d886d290100be38b802e829b0d840a647c38c222bba3dec04b01ad1ece06595368f470ad4a88479b97fa122c5fa4785a89649141df4731a89623b2396c32919291ca65e38bb5178213ec14c4721a982375a0e1c0c103861c7e32287d085930ad416394cf059204749e24715845e368c3514429892234220f9c6df03e5041e0838428808f011c39646edaa8e0ad450a465385fa142230ac2ef2779183e0478970876703dc4cc402380460eca140c2810e6116ae03687ca87ab08041ea44038df2100a28ec213131d12a610988d6894f33b48ec44a18e0a129a1d9c01512ed05f6191817c824b085c09241db8b02076a188c4a907664ada15fc87f09550aa66638cc50c5e104463c425d8e0e1c0c6a9424f84de4a32101c26f11210786225851281a31c0c068408b869e1282035c88d0c5d01163088e1e805b2c0c4f384151609002e143909c8003401400090030c2201147f9806b1fd2002c01686ed1e5e080c7dd88ab12121852016c00120060114802806b1fd200b479783bf04063eec0458fb5222e08b457688a708e6254a045c06b1fd2401400090031e5e080c7dd878503c100060f0900500d63fa400083750f6a1c3c0228ff3001646447da82871f8a093c1d88fef1a7a022c7dd80fb2279093e0358fe9200a1c8479781e123223ed415482871f8a02cc6a2875d088654ec00585ab1fc209749db41e1a00a01147f985bb00d63fa400085530e2a0784801400180d6)) (q (ReplayFast.packedGroup 6 0x3662d880d90b6502362af9151091a0784046815b0d8a16cc246813d0ded04961c485e301dd03662bf8270811b46f42af8979062a013422982fb087602342d985b1056a15fc138945b067212fc1a891ba811b114c2af804d12f2454417d848d0d3e023443195490d8a07dc22182270672299c0618101113e35b2046c55f062a25e41dd84950902123421d8225011a049415a859d0c121db406c84ff14d2150c0e293b3026a54f43678d88826b0ac48ce408d811a095413083bb024a25e418a855f05a2114c21d81350312087401d8f2d1e3a3c9c41d85ca843b1564114876f105e08747c5933d1f290876a8a8d850d9e1a348fe953c831309847c98f290c4621bc01d83290c7504d61dd8453011a09541308979062a08740f081350346062443841a39f1e0a1c7af4189877610ec229812505a206243678f951e5a188c24f931d0fd611ea0c4c1e1077610ec22981250ab20b440c482871f2a068c79641e18abe1a9a0c4c3150abe0eec2298225087625e409a8f491ec2160c24f8188811b0eec0928979062a0b440468f7d1ef23dd40f08025016635143ae8453088606fc12141e18d9e1564983871b0076210c023882f088e54547bb408d88a6095c01b83bb024a25e418a855f05a20234a9e907b20ee1a9c36793072a3604d60df875d276e110cab7408d862a157c112812512f2160c8fe890910c6123415a80d909fe0214392808d059e1b3c86c408d809a1c94a2d843b011a29a409a8085059d04d6367849f21bd04962af897905a2114c0008125006a464409a81e104b20984a9890db124216ec3038def010a002a12cc001208641540bd825b202e47f4455890920a212541f98b0083c3157c4bc82590b660e0c15a822703c2195212cc979091a096445e86550902182212cc2b52a921af4a884135826a43aa113c1e7080904d64bc90fd062a441c8c8906508a60004092803505a205ec1138135021a0962113c261006a1cf43a087e50ede089c28c931d04b310ec8814125a322114c1dd8fa112f20c547ce82590abe01347a382d10aaa000401d82290ed244ec17d812503c22182092cf9107e204949e48f9684b30eec7d091911e8e0a1c7b380b30eba35142218a8d29a20d2c121d56f276d083e17f8110815323840d289d280cf438c28d9040808f019c7e9804701523f5c1db89788153019c7e986fd00ce3f4c38680a91fb6019c7e980470abe188c1db92f71fbe16ec2a886cf041e16bc30385db0b62210c34693b0844b2d8c29c420f808e019c7e9856b0b0609e41058fb683131db406c8d468153019c2258fd2808f02a47d48fdd1fbe152430880671fa606242958563000208941f483ed19aa3f5c7ed85bb0d9e176c41f8835041e200c7df8045008e3c82107c0a91fba3f7c2a486111f6e083c269422580ce3f4c0c4852b01523ea47ef804d044a0a1c7df8d692812200c9db834d056a083c48f42259fba019c7e981890ac600047ef8611089631f47ed8805285506260338fd30312019c7e983ed1fb60fa47eb8fdd19aa02a47d48fdf044a3c84132803708a210ec00085c30df63f62112c0671fa60fa40828459249e027410787c1091e19520c4c27722a102a603391bd1fa5019e7ef818900ce18447ee80a923223ea2054cf2106de02a20c4c0670c223f74303810527ea0adc7d492e30f6a1c3c89d8041076a3f5494a81891fae34f41f98fb726320a6c7df41898c0e090c05a83eb2512144c1a984d50bb22a62033c1891f7e02cc10a836f044a3f748c88fa901523c84020810527f2516c160806708ca25042a2418983123ea425881891f5200fc1808fde831309647908fdf00960dbc9fa8fdd020a463c0c4945b0a5247a42d5818c84b3012c01c91911fba147c7db8da3045a00047ef85bd12da3f6c17581d124623f5c48485891faa230c88b41899fa63edc3688fa90ae6153411288ef0aca00047df85bd1f6e082c7e9835f03123f1c3128d410ebd08967ef82251fa61844059891b1f6e0964082918f251223148ad42599e42360428f42259fa618442a48fa90da24b8c7db87b922ca1b240428fbe820f3f542b88fdf0c223f64320858f020e3edc22c8f21044a09e41f683e913363f6c7eb8db3100a1b3c4a74225809a014c1128fa8820f3f647ef820b04f2041c0298fa8820f188c1b2804d04b215cc7ef85550412184426988330e1e1f941be87651f7e16dc2dd80b31fae0f941f1849d07e212947ea81071e4200dc3f780fb2811041e08387e284f30fb41f48fdb0a4e3f5a13bc3b91fbe46f47908fdd0c223ea4026822507563f52112c3e112fa0a1c07d94091f7d02a613c8fbf044a08647e980391fbe0dd414387bf0ee609dc0544279844a3f4c01c80851f6e095c13c8fde85930cd4198427984323f4c1ba87bf0ee609e2112c0791fa6368c7d4855b00721574350806507620de47ea87b50f7e1ee4890877322ca0b247df822523ea181c3648fde844b3f4c2ad8fb7044a12c61438fde859301e40428fb700c2095c3699407272509e67d48fd30f8e54ec143863d1f7d09de0008fa91fa60a1c97187b922ca111432586cf1fb609e413b8fd684f30fac63f849118d109de0008fa91fa618f47df85bd050e00fc198821705a202ac18092e30c0e1ed43dc877f22ca09e413b844506560a3436186cf056e0d547ed84b1059118f619882d102eb) (q (ReplayFast.packedGroup 6 0x4245888acf0bb20ccc58780e3055e03b456d8887068e2be4137909a83d32ae40eb8b1502122c4456785d906662c3c38181b1099e038c1578adb020a17b40f494c315f21e841a2822d2a79075e1a88353079a0d240eb82af01a9075e57c819715c62b3c55c821b15b609bc14487890f061d6c3c687a502a253e419681d7161606dc14282d5045a406a084c2b513d20cd4571810906920d4c57c83cd159e0ac456d8ab901ba09bc10d81510f060a22084caff0212122c5874109962a0cd45718109068e2b3c57c834d11ce24b41a583611572086c10182bb089208b48214361856a0cd41a3892d13660014101c34715f22b3c19a82b51182231c6d1836117a6320c91293b705622ae40cd8adb233a080a1b0c6610d121a8430d434b959e0cd457186410c961b3c5898ab904360aec1a5828b0a5e526a15dc33505762b8a1a6c6ab056a27a4103833515c6039c320864b16260d3415dc2b905762bcc1588d7e869b0ad44f482070e0a144440a87a529360d2e137881a82132c5495082b513d2081c19a8ae308222c2c57f810916261124a51433586662c3c1a8834f068a2c541e6888b15f10cce2458afe862b268430d430394ae33fc20a8d00860327645eb42ff8166534216ec3bd0d250b6e17182e11f650a5e2cf89c484f3186442541518f1a1e940a8413382660b6a13bc455008d09661f693b300c2094692295210c3507fe38181fe848719fc44f422f916a36cc53242278bfa17eca4a40a385ba028a10ec2b1068e27320f6c19724f5079ea2585870815051e13e814681c3160407041e185360f0ca558803039f110c36941a3a526353a0b6c08f15fd056e06b88bf11f504ce0f08dd881b3215428540a780e20364099858301c2056c053807102da1a840d1929504a20c1417d82af091a29220d1c071248905b62c18071233a16cc2c180e102b6029c03882511ae60c1417d9295055e122c524415b80e24914157850082670eb42b0849123e9041e08390352076409c4ba8378820f08a49828769215e24dc86440e1876250ea053c2d100e2160c128882302c60c1411780a7095a160c0388251060a208c0b182d1045e029c07084911ae5029e16880a681c301c406cc2b1248902e69b6903a814f2d941984089807e24a201ec03d00765092033d1bb051d015e22180d8808b0f943f484b50d7602e201bc0c10c8a32d200bc017009a00dc11281f503a246f497b80f10a260224082804500ae01c4033408982b6101c0f6406784260abc257824a80af3d0c50c87472a6d005e21d804d006e08940fa81d1237a4bdc07882b50a26056c06988c7080e1a1400b8353068e0f7c7a18a76806f46f401b80d4802f0ee400b403780ce114c02692f701e20ad40478105006e01143a38451091611fca61935911f605b402b80888143013c19c842c8113234ca9b83af0662099c815406781aa0414033848b006d019e0788037008a1d1c04782b5009a4bdc23f845111c6530c9ac88fb02da0bec02bc3051e8654da022c44b0089014e6158bf901a22f2a022c0f1008a10ec9f186850dea014c18b4045809a53eca6193ef0876264201bc0f10896454421d852b006e011434293e3016a0f8c37a80538716056a022d1510a564654078844b006e013411281f5080e144c3cf403781e200dc06a93ef29c6015a01bd3ef22a214c421d844b009a29640268d69006e45442a3843b0896114c228805325ee03c40e780451f26019c7ce80891e8101166b481cf01c201140008ff51fd6076c7d78ff10c460d942b88841041238ca022c1cf1ad2029c05090a9008a43e2070c27f18d102860868035039e4c3486982650412035c050857b0c71029e01a905720be416c829901f226e41341b2810d0c4615c4055820d115d022601d862305ca02247cc8f8d1ec60a1c48b836281130b94311888110ae217c3f28773263a068c428406780023c6c7948f271e561b8c7924037a2a214ac21d844b08a6114402992f7009a03c410e81ef03ea00dc6b480670112454429580f1016a0f8c5cd8c76811312fc0e790f720ba441c87f8ffd220a3e6c87d90ad06c2016c10482e50076043438c873e80cf4ebc42c9195081a015e916879e806f114c0d891510a8e10ec228805325ee089c01b8f2d1f423e7c7a2880904c63df201bd2f700a61144229843b0896089c01b9061220a079c13090e6806f4bdc02984530876089c01b826504ce410201bc3650896114c0d891510a56151c228805301e2019c168834b276e00dc7d9905d1c6a41948279023021a00d41fe862322ba15c402d820d0d961b1c199873d01124d9423180570eca029c2e080e0806f00dc39f87690ee21dac3878727106a52649a88fec80cf114c8a8854708a2014c0339065000204cc87540678896114c21d845100a603c40838fb30d1e019a083c1b122a2151c4048cc30f4e041a113d0591fee44047ca839121bd0876026821d044b267c3ea421d809a23ea0e7cd2316ee133469540f187564544294804d039e0ad48a885310a52013407841cfa87650a43e88297242a22d2078c8c726c2056c1d280f1039d079e884851b20010786170859a83b73f0c7d782871ff9062610b864525f1056e0268302811b0edc046813d92f2157c0f3822703b612041c1408d827a02342af8979062a0134546945b06a20d142d891bb087612fa09ec08d0abe) (ReplayFast.packedGroup 6 0x310c60d8177098e133c2898c3a82ef09bc0c386b1102e05dc6718c3a82ef05dc10f8b4703fa05641208c42830f023c10f8345083a061c5a3426f855e2f3c0ac8c43043e2d1c0bb81fd17fe4aec3d6881d19c6456461d415982b20d4c5a3415982ee0d445ef812f03620abc02e807906922ffc5e7826f06a22f7c0bb8047161a0c6432f8bef0f4e19fc0ac87151f490a762458c0c843f032c60d417d810205f4097862680f705bc34682b51aa201ec28982af182232b419485950bda087c2748d3f09da14da10fc47d00f71a340b7849b053a353415a8d51182216cc2ca840f1a6e0abc65686951a5633f4a37807b2896032c10f8d5e853b0ca460842758efe09d2101c2c704062592129c28301dd06062078c2a81cb30fc5e680d117f902e604780e480f331f41298c9f069a325c0c0870901723234339833d15ae08144978079098e13d426f95510532324c40c881529be1aa40cc83110fea1ff462c85a70f2a0d1463384fb0e9222442ba864c80f30b841298c9f069a325c0c0870901723234346833d15ae081424d833118b2537c32585b905324ca414e846b28f621ac09484c9070a01e43fc8c9311da4adc496922528810cc61a28c6706620d3c14c433184a6327c1a6888b192d0b860c0833d06622b5a129c181067a2b5c19882531926060419e8ad7069a325c05c8c8d06b2163c638837b0e120814251881927820b821acc25319260d3464b818101723234339833d15ae200426582e186a60a62129c34d192e060438480b9191a19cc19e8ad7040a055c1a98351053231640978327292e1904268418186c2327c0c0834918cd06061b08c9f03020d4462c4181993a0d6414c80b9191a0cf456b834d192e08140ab812f04a61d2c170818084a732741ac8299067a2b5c09783630dbe0d8464f834d192e1d5c3d493a303da094c6498c6305721acc6cb436386c2327c64e835905320cf456b834d192e0d8c62c865f06ca132c2688c9286cb081428887550f310d8e1b08351193d0d8664e835905320cf456b834d192e08145b384cf102e1ac491a8c6706c20d1462c4361867a2b5c17094b286b30d3424880cb01f10d362458c70867b123c19e434b8e762f8219ec08f092603e2198c32917850b861918bc2817311fc63840058662001417080b880df01bc94a4333a4520cca19acde702290cce15a832f99c60352196c32701b90c261bd82dd89be32fa16bc2d709be2ee216bc2d709e62ee216bcbbf05322f1c2638bc103321c140f142d58166052a160c017077d0aee1fc8890854f1954154821b0e490a7695191f72aa10a6e00b8060852714ec1cc40cf845a0d3c02582b52766033c44480af0562463c8de838f00c206340bf42898d82013a0b4c5fb11f101de0b48076829b082c0a642858de6262212cc29b054d02f62e280bc82ff04140bf419d8a5206720a3c3bd028d08be166897e810f16040434227807e2442011c0210045080e15a822683e301cc28e41e98d6e0cf20d4c0c10951018e1008062833b14d44de419b820a066a0b3c1050581058e19084cf12d503fe36a8307014102e616b82e31f4d02b605c902680f70f3c48440058002001416a83308053006c53383cf00f603fc29480ad0dea330425e93b3005102b61e791152ac607c405640ff879e06a43b1895d07020fba028c0cb143501160f48051008a0ad4693816d0d660d446018c6919862084191821b053a368c07ac19d2081011602289cf16ed0116286879f00a201141c584c703d2069437a83dd131a4f144e1816727c610849f285e50a1e33cc1ac8d210cf611a43fa882906a634ac35583471a090116263850d0f3e07a402880ed01ea143c4c6804481eb1de437a912c808b0ad469381a5001e0e143cf93c507b60f641ff80f513862de469083dd02c61a94679804514a619ec65387f90b2103d607688a480a307a4286879f098e22d402886b30bf649b436e83d9003637cc3e9831480a314340f484c71a56133c1e6879f003622d402881a50bf6005c117956301e24a5420580f5040603fc4e38060845f1e7c00d88b5002e17ec12c840b045e03d410180ff00c2160c30d42598a52006c0288017034a2de41cf806104b206a4200874e84b306948c980410e562572101c1f500320892078d2ff16f20182028c1a50bf60e7421793e5097e1bcc1ed805102820e6c1c6842701e2198a0f4c8f31a46132c1a983cc82a30c24283410f8e2231fa06ec1e9021e080c5a4828518820ad45118bc50a1a24cc1588bd101ba0964600948b02a21d4a12cc203050a310415a810f188a2d2451184111852307415887050d720ad42fd958325120f3c12c923e850b043c622820316922f14382850d126608042ec84f9081e30746078c2901860abc076888717a2032406881d5180230dc22d83cf11fa22b444b410f869230746008bc5021e31041018b490a1a13e42078c0f18520abc2da8bd1049e30da087cc1d056a288c0878bc5181e0ac45e882031692244c51a8285186e093c1a48c00850b13942a04203983a2f142868203144613e42088c41181e30a41a982b1068e0d3c6228bd118020a1406d86ab018a09bc06e834f05624b6439a8289065e1eac3c98293046e0b748b8428985a64a5a101c0cb183907a661e848b181d075eaba8bd48213048c02140e38666042460b8ab903d20f3437481d7162a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c07286bd29260c844d386288263338c082822d069e463c8c882af056a530c1c7848b0262300a1cdc373219d0e66246890480a70ad478f815900a6103c072438198c2103c62f4377825e0c8c0234373820a03ec7be935720fd01ae15a806a837711bc0dd436986a208b21b2d46f0cfa1cbc2ec832086c72254186407b8bb20c6c03d8d5281370ad46ae91bd020a512c04d8115077e0d3c00f860f0f790d864ab8da30a090d664af8b8720f90d366e18cfb160d0d2e24888ca8387023c0e185f2867b031c01b43318c22165a197c8db06e905de1a3817686330c0c0b3431586d2320a181c49303350c066c1921e85ef0ad427b418d856a006c18a40af815e063212ec3ed002d075636182f714da023c6718b05091a13b40fe825d03a90bde0d880fb065d097612e82f70e020ccc6a742f786663542079c0f32ae50bd60108481074d0b8652a8a4f09922932149c2fb000a2f52028c48d00a20a4c17082b516c614f4275831485c31e7c53388e50cbe13cc1f780c30bf10146246879f052e01445334293891a1254147866508aa0aa4149829796c617da149d539025e011c1919510851f06c42468495051e181ca5e868114ce07f414982af2a22218435185d91e862e4c023888d05520d1414b840f099e280468342979a6232a445d84288527181ca5e85052a22218465d831d0bb20d1467b874919e10a3e24689b114ce34cc6a48b67055e141440a95111956261467c406da52a01b213ec2551ead09ee48f835117ad09e61709040829709ec0a542779782176461f42719ace31ba120c49d2aaa108c2658b4a8473038c09783cc845f0fa400b420f85ea1d120fcc08f01c507a686880652199060e0c19040836b0b7c1698fce834354bc69d4153a0f6438c1bb903c828f038c09ac30106460c7465e409995522bec5958add11762b52048ca83149218dc06c812f064e011a043c0b50789019e01e8faa80cb10f403283b108a2019c04c844d07de0a544084067810e006c35080670a6a14ec13c837e80cf10f422a8451028e021c00d86a10aba1904048866d00ca0ec4249848b045e0bdc09a8499052e07a42c182d1069e0adc1a29295051e019c352849d02a6090406c83291505054e17981b52a7904d6350806508fe113404c845107de051c04385330da6172403082710b5604d414940df859e248a04bcaa7059e037a032c45100c90246226809908a20fbc05a8147010e1a842ae8065076211fc04b80910b0647d42d58951026b20e465a93b3026901960a386a10aba019204bc44d013211441f780b5028e021c350855d076202442bf86932331024600d8091113a09c2048d4a70da60adc94a8096810f0264350855d056a021c048844d08a2197435b85ad294e1b4c611857f07de030c04bc9bb07cd024604882b503f1024615a8087020a023c07d80990d421574320858f05a24bec2d986b7089a16b4a53837f23ea1b4c2458c2307de15fc8c780cb0192030c44f83e7093a19a421e88110122068422a823902a607bc0fa84c1055a35b435280972a7a06d4190872f0bb2083c04483730f6e1f6c20f841716c22eac5c88b730b8e17c2107d00b0f9a25bc1078f82836b011c6f589a5007a0dcc3da87e5190a02b204bc08f056a03740ac89490fba090434b81b510d62fac5f28ab51792025c59b4241864218a420b896a847303a44bd87d083f31a8490c409981321a842d98099095a160c13e41e7811e0d44224409981321a842ae81e7056a09da0f3c099030f0d4c06a409989161134350843d077a0ec41db81870c0e0ad42cf87ff00c226ac0fc8a77046e026424980e281331574320858f0652026434b8713010221ac9be881d14ae4a9c120418787621a842ae858f23ea1b4c35b92190926038c117868303ce4a3c50c8a730606249494a88770472061a0f3c2f70b5a15fc350855d294e47d41de83b10716140ca9b83292a7a079c15783450e421bb40e98311850e37aa120ca7514f2090433987431001090653f8a7911e2081412041e78da6466a04cc31103ce114404c41e7889a0ad4350855d0c82163c00b806500c21ffc289823714ee079c0fc43118d423df42ae858f25f6021c2d991f51ee23dcc7a5855301320c440878493091624941b880e323661ed4102914f1c190c46350855d04ef16b42bf94a70db1026604c8215889a0fba04ccf7123223cdc04c930523223cdc2ae86a1045e3da416c8276813346442ae80250d42085429285cd00ca1a4c905837f06960262170cf7d110641fa163c67f23b109f613e88d6845345e4114429d86f6005a137c8bb196d09ae1ea81131295092e6028a1708263032101c2a10bbe21d20f3c26b0ef621a434b406d849601b40f341a3834629ba005c00b21d5061e6578cb1082a28fa0bbc20308ad05660bb8c43053a30ec16384cf030e03740ac8b67102e20c41708bdf0dae47543548c35123e09bc45e42e1853a30ec0bb8c43058e222c1a28bfe858f0b1c1a78b46858f061c06e829d02b22f7c16383271586124c45e426f853a056413742c782ee310c5ef818701ba0564510829d1876081c163894518690b1e0ac829d143222f4137c30905e5087e3ad93a0830f0a740ac818682ef056414e8177030f124445e4177853a056450c829d187605646068353168e03746ca8c35144216d42088c2682b301e410f8b4702b2) (ReplayFast.packedGroup 6 0x42642de82091bea4c1417382d10d8617cc2488047025e0c6a104c207017608040dd820908a21a8a104c11527de005c20480c312e621820ddc1d501ea02140dd420781760ad42488002817702ec100c10503db024c7a140bb812602ea0eac10503d902ee0ea80ba83db3dec3088f7c83ab041414e82af12cd06ee1329099050e439a05dc0bb055e512a05dc105017637d40478115093606ec076838b078e4a5403686f92a4248aca5a8431003e1d9c29141bb811e045424d8461056a000c08288612a7234d42ca8f7b21aa40fc10d92e305521ed46dd870f21324ba414385770aea17d205dc08f022a126c15a8003087606ec95380bb00da2184a9c8d350b2a426481f82870e5906ee9f788aa836b0ad40fb82b3184506ce81a82e521a1068680d9305211d0456049811482bf040419e411592b61234245815f19c606840478513055e0744a6181150db6136c23641a199c6057c28982af068a0d441a7844f05f6195ca6183050de2045425987d0832b04140c1950100b618b2098c10501f604c43088f7b20fa4d5c866415f82be063667186e080ef041407d8076830f041407d82788307041407d94ff29aa00920afc105056a0e647a1411f9e86019408f8f7f04fa3d1a08fd5310341042e46481b5030500762ff8601003900fe01f86cf065d03f61638290814b03f40ca80a508f103f62dd83cb079206641fb847881e31e5c08585090c4a08fc94e405180a20ad4a0e405180a20ad40c3405181fa201408f80fd0dba0ad400d81b302ce1344078808d00c236e417b871703760142078c11f01fa1b7415a801b0366059c268822d02be13bc2af89f9027a4a441538a69055210ec078865482bf01846dc8d590e2d047e15a801b146a1b7407ec065031903c6192854281cf2a9c194893c813b057c18c84c480a30e0c2c080f080530824106828a800701e404e8cc900a235241038a6d0052350c0738b7f2742104469987530ffa1e94aa980031aa20d2468586ad251a093c0f6918d095609b46558cf905720f048b183b28007027466480291a86039c5bf80511a924e843ad887d0006554c35491d5092a353a04ec0291a86039c5bf819900a20272001c0291a86039c5bf819900a2000c04ec351023d000e103809d0052350c0738b7f00a235245828a6d03320804aa981d5199250640978e071e52011c07e8002840f0abc65580510052350c0738b7f0332352408f8c710692093c68540e780a2039c103808f1169081e0288d49160a081407380291a860d4c6a884ed0b31039e07383531aa1039e0288d49019629b4103820f042201446a480291a8613243548495288a039a107c20f04230d3c664420f80a2352458280291a86132453681d5013a056404083231ef107560148d4303aa06640cf8b7f068e342a0eac05103aa047c27a8d2683ab13cc6934051a45200a46a18b7f03aa48b46a84029838201440148d4880a329b41088d510442083c110821100a2064c08f40518422088402884df1aa2097c6998b7f1a92133c1578cab011e030c63882811176342c35f834301260d1449d806b03b5097e1e784c308b5014608282af0f3e13b4a6187a102b20144a9e42218422023c4ce80cb034a138c289834f09da35243cf8045278a031c06090e30c8a32ea108c35316fe023c582835102b233242f98376805303ec9ec84df0051083e5bf81d51a86070626d851282b7124442d40a3853a0efa04dc70b03c5024e1b4805080f70414160879e80ef433c873907f0f223df2028c105011e0abc6d181012322083c8de822d231e0bac1a7834500a201dc289807b071e512c4ab836129860efc8b184e880f70cfc15a81310916338c2764077820a463c29491bd2322012c157808f042201dc2829163296a126c37986f9077e026c3d78363120101de08291bd2322011c8c7852d0a560cfc02582af011e0ad407d821112ae024c061813100ee028c03d861116fe342c0cb811e81470efc24880470a5a14a4345807b0c2205644ca8d810c620fc4a6c83a9009e46c433183ef0966003a03dcf7b216643a405190cc80ef041415782b50cfa05943e8819300f60efc03b947f08e606ac144407b855e0ad408f831b00f609c45db8c4718e61a5462e4131820a433c873907f1efa097c1b9411f9a922dfc0968d50812723ec0ad867d114e0d62028c105231e14a4116834f05d646f48c8804b1b46023c098805111f6035ca619359016a024c0ad8475114e204a049c2af22c652d408f83a90df21af2028c105045a0bac8c88da3055e0844028850506c6458c398860e80a304c4080822d068a0d3c8c791bd011e083c8c8804b1b4608441ce8051020a0abc080895723223d5445c85dd0262463c296822d068a0d3c6d191bd067e023c107804b012648c40e0867d08fe0d320e0c52b0a5a1b0408282af011e0ad407d811f04421244190872f08ba1764a6c83f108361f643ed913b0f6e4c641b88f8104b6420a08fc105011e0ad4a7183bf11ca286c147849a8127041404782b50126117c233811f06ca10da028c0c3020a463c2968529237a464402582af056a084416e84df29b20fbc22f8663085e048c02781c10d160efc028439d818614b408282af056a03ec1ce82dd09be53641f7845f024607041df85be873b030c1ce83ef08be048c08f86790fa10e7615a8159055e023c263923105ae)) (q (ReplayFast.packedGroup 6 0x131c0828065011e0ad401c85b30a7207dc34f8077023e54f4367804505a21d140028121059602844d793af1a55011600e9191020a131c03b811f2a7a1b3c15a85b317d214e40328115013e217440780ad008a030c08883ef02a20d9c1f393af0dba1ad40da838b0a52057e07087d105ea06ba0a8c2b509a20f3c4724111856a023409e862e808b04540228d24815b06c4065804509b101de080801d056a01da04fc01d056a16cc34681012322131c082809f00ef01c4431807680e300742c181010352032c06380710449027e08f856d2a7901de00e82b50b660abc01f400b8016410a01fc01d0d3e0ad407e8d29248a512c19b94c31bce0fbca4f84bb128500e6248801d013e131c1db807707de030c1d88065007e00e2051c01d098e0edc1f780c30762019401fd3af071617e201cc2af056a007436984c7076e0fbc061837f007e0f9c24e80c90196025408280652322120c0808f152a8a0094051835505a202b44a184bb096a1f4469488952a7a26944228038815b041400e9191056a1b4c78a8025093a0dfc03283b709060ec423b87d1035612dc07491d9060e0bf407394ff007300e405640e7a1be044485a40ada9fe0dd43da87bb0fca20bc0568287213a1b9484a40a3a31206b423b87d0807f032c04a8105003a0ec41db81012322131c0328115011e527c94a829507162a9c01286f90dea11fc03f803f034e0d1421b85f308bd00fe082833506aa047ca9e89a5135e37ac168803f112635b40ef409f898e00741db807707de032c1d8810100ca04540478491013e527c1c593af01cd027e15a801d0da6030c263806507ce17e408a82af0196023c15a80a3035a027c09880b706522a942678b16816f32cc68980b71b1504c66c783291639027e08a808f02620264194809f1b5504c604782b5081e04c46d68329165d04c6207808f056a027c26783291555028e04a801d2322041404787d11a52225408f953d0d9e0c8204fc09f174e09bc68c409f856a133c2078baa80f700741d8949f252a0e2c2b786f9066e275a03bc095022a0ad403b807b0146027c075c4910a05027e00e82b50d1a1b4c0638101003a46440328115056a0abcaa2899f006e0d3c0e688ff013d028e0d88105003a0ec41db919100ca1d1c14a9295093a06940128d29039a34ec805953d008e1b3c26b407b812a01dc04780e3020a00740329191076e120c1d88101098e045415a94c3092211fc36980a313be01ec1f8819d052a4a548ce8deb004a18b4a9e89a5050e01fc1bc8b7d201101ee08a82b5124a023c071878b020a00741d883b7232201942c7919b00f60abc8a787851e2a34ec805953d03a600fc6f540a3856a00741bf9359011e46440328115275e0e2c1a892bd0be6027e00288d280f70ad444d4077811e038c263801d00ca0454374832900ee17840f340778922277a00ec11500f601dc605811500f60ad40ac80a300ee2cec075808f0e16544400e92ab18121204a3b84df0bdd007603b807b056a056448181152a221c2c0518b3b01d6023c24d801d08b64aac6044077820a0abc051815101da05841df944b072e0e4c1c280eb0186032415a807b02b20454047807711622b0454e8abd00620b743858ca5157e2ad404f93c080ef041415780a302a203b40b083bf28960e5c1c9838501d6030c06482b500f6056404781310e16057c4668b41092200c406e8ca50c5201da098c105055e028c0a880ed02c20efca25839707260e1407580c301920ad403d8159022a023c4868c2f0062124465280dd129225ac03bc13100ee1544235415f82a2041405180ed02c20efc1c9838501d60ad403d81590e16124416e815f01ba2ef45df85a724a64f020afc105055e028c0a880ed02c20efca258393070a03ac15a807b02b2124416e80dd02be0d441b48c131b2a04c41938bda82bf1c2c0af8819102e1fd441885a718624a64616415f8e464f0461c415181460ad403d8159020a045478f8ec9028e124414e847f01ba0efc1c28151081e30840ab85a70ff61fc43a88815092e1c8c4f58351185505460a382b5055e30945e68c2f02ae169c3fb87fb0f261d44a7c84970f360d144f54147856a05640478abb081e2b02075c07b022a0ad4a9b801702b203ac05a89090126051c609813081d701ec15a80a3002e05643de8c1301d604c40a3c07b1806028c1e68491022a30645dc808f01c60ad40ac80dd03ce1b9c60f40eb814601ec08a8c03020a0b0415a9537072a530c157919c814701ec08280eb0196028c60180c7018201d416040eb80f6045415a80ed0f65028e15a807b02b2023c0658017120e057c0498c1302620d3c0a3407b820a07b4051811502a203b4075944b00f505461098151067a028a0a8c0a3022a0544100806d00f7032c03d4151820a445c0f640bb8a2a237419b8de0814702ec1008151014606ec08a82af289646744e394c303aa4a9c8b18337085e379a0eac105011e23b424d41bb855e0932051c213022a14a429a858d184601ec05180c30192162c29a82470492275c940862a8147041404780a30699054610081bb055e054433286a2837708040ea8213055e1414a2582ef0375075633f820104260abc282944b0cbe0d540dd830506720cdc44741bb822a365c28a86f5112a0e2c03d40bb8126081c0ea82010176041404780f504ca439c0dd8299010a) (q (ReplayFast.packedGroup 6 0x51a401c9009206e1744022407b811e0074032800d076e00540198101003e0a6401f83b1006e04541c594e3052a527c37a83eb0dba012404b4077803a003400a80330202030c064801f0762160c05387d100ee01b603d806c80ef007400a80a7046e00fc15a811500f2163c31f805d28da023c082801d00ca00dc00683b7002a007c14c8033022a18fc02482b500f20e04061803f09061f442278047007a04bc23f84df0872041c0bc82c30115012605689228067007c14c8115011e007415a8105001a0ec4376929501c60a54a71838b007e005403283b7090602d4a6180d72a4200cc0248187008e04bc0d0827b0b7a047c4d2930506ea062c804903718fe1ed4022c6430299007e15a801d007e1adc00683b1076e019408a80cb0dda538c29080c701824f140e681d102ca027c22f4015855e0ad408a8079003a00340228583248a476469485ab002a007c0e3942900f63c7c31f832909220176643840f19310116082801d001a0ec4032808f008a017417d8217007e1cbc27094db0c66139a02ec00d011e0d2a022c00d011e0d2c00e800d0762045404782b505da00fc35b872f061e0c341b186f303de113c21f86ed09821d1a01fc491001b00dc00e8105022a023c15a85b30a7207dc5f4869f008a024c0068c6910c203b40da85290abe01fc4d78ceb189a0d146b6865b089e36345db400d808a041400e82b5006e045407d800d10c61b14aa485bf08963632006c045003a0ad42d9869f17d20454047805d2a721e8c3cf83230dd200343178583055e0d441a285ab052200fc3158605096622da02ec0a3008a026c374805d121203b400e82b50b6601dc05a94c30866194415540a380ba007415a807f0b65026e15a801d0b660174601807f8196242407682af07d600fa02ec0ed008a007415a85b30d3e07dc29c8065011e003460180cb135e2cec02e829311ea32ea02ec2af01960ad40ac8037022a10fc227805d0bde0d441a28bfb01360392006c045020a00dc006844f1b1900360228105001a01ae035825b04c23e8a035cd2f1e350036082811f003a01942418045056a16cc346803705c600344d6915f0f7620bc6c2806b04aa3d0421c8f3e80d73d4421c8f4e801b041408f82e301f605ec006900a808b007415a85b30d1a00dc032808f01260abc035857d2a9205241f880ed110e0114167800b089e074402380a32986300c8ce807f16ee02b40b640a3803a0ad42d982af00d605240768887012600dc02282cf089e011c032800b0afa51e41f895490d1a07dc06483eb1212538c12180e1278a1e74474800517aa01fe082803d01f62694a9e8da10c61011608282af056a0074035814901da221c1f895490126045463480cb008a0fac22782d71212011c08f89a51bd651a48af90390eee1ed2022c2b518d20abc00e806b029203b4aa485b3012607dc29c8037008a248a035c01d056a16cc15780930d3e14e401b80650886375c03581b50d7a0e2c2af80e128964f1418980bd13160fac09980de80d7007415a85b30d3e0abc6eb844301262fa40fb8037022a21843cf82cf00fe113c0e8804700d6137c1a286c080ff0074049869f006e110c46f875d059d00e608a82b500f232242078c9a806f131c01b8039022a028c376801d076e0ad478f863f01960a641f78065018617e424880e70652023c05684c7006e00e408a80a30dda00741db82b51e3e18fc065829907de019406185f90922039c194847f232203240478179068a0444094843f127601fa073c9bf193101fe15a801d006e00e40828115098e028c37680cb076e0fbc03280c30bf2124435b847f055e4644241829900f218fc78f858f00fe047ca9e89a506c61b3c30993050702328458f8c4880ff08dc69491d90522064c17e866f24e2041c0ab807f0e3a323a056c2d1025e1d1402340a3803a00e41d884c700ca0e2c9d780a301da0454065949f1369028e082801d00720ec4a7180b50716024c2638065275e11fc2489295076e04543a389cb08be12dc2018d29013e0a6451e811f285654f204fc093022a023c0638347069e062400281788073131c00e8065022a0ad42d9853910c231a40da80cb0a52157c1f780c3079e26d49d786dd0d6a057c1c54037820200e401b80ad05a2045415a95370196131c00e809f076e0fbc06180c90762464403280e909220374051824101ce0d1408840e7822a0ad40ac953701963b240a3801d2322163c0478129087e24ec33a8811032a039a074c115056a0564a9b80cb1d92030c064801d07620edc8c884c700ca023c1578351068a124406e89490d6e0444094893b028603a444a816281d30ad40ac87dd022a051ca9b80cb1d9207f400e858f020a1f440748193052206dc33787570eb2219442486910c2e1b3c09ac18104ed044617d845f0312048c3e840ad822a0ad40ac953701963b240a3809f011e27ac3a2812f008e12441964037803a01948c88101013e0edc24183b1056a05642638115011e0e2ca718295252a4ebc05681110196031c4cf890701c6512401b94c9026a0e6a088c0a109220f3c47b8449001502b61a7834501420f3ca2486ee8143090461c84231865027e00e81150f4604f408a801d056a16cc60180cb03ee14e4263804517aa0d444c94045803a1a7c065919100ca023c16885f3000a0abc165803f135d00e6080801d2322) (ReplayFast.packedGroup 6 0x53e000945a82930004a0f4147800251520a1c00114cd04ee0009264826b0004541413380121912069c00101a5035600080d48263000415b412d800227ca095c0011145045e0008a42822b000452a411180022912083c001149504160008a4e820300044f14031801200c207ec001142103ee0008a3881db000451340eb800228ca074c00113c1039e0008a3681cb000451440e18002298206fc00114c5035e00089e481a3002424c40cb800227ea064c0011475031e0008a408187000452e40c180022a1205fc001145d02f60008a80817700044fb40b980022a4a05bc00114e102ae0008a16814b00044f340a3800228aa04fc001150d026e0008a88813300045484097800229f204ac00114a1024e0008a1e811f000453a407f800228c203dc00113e101de00089ec80e300044fa406d8002289202fc001153501760008a0a80ab00044ff405380022772024c001141901160008a08807f000454b403d800229ea01cc001140d00de0008a0480670004507402f8002296a015c001152900a60008a8a803f000453f401d80022a3a00dc001149900560008a1c802300044f7400d8002297a004c0010035001e14382290889000600e9191020a007400683b1076e00dc032858f022a023c15a8483002a00041f894e3052a4a5400382cf004a002c31683eb00b61d1c05f803f1042038c00f81832366043c6f58801041a16f430f86710f91001e082801d001a0ec400094e3006e001c1f580091b1a1244004801d001a0ec41c586f500ca538c1f586dd01da527c06586f9022a023c15a86b7135e02e4190862912d60d144d34009801a00741d880c90196538c05a838b0afa4a54076806d05f1001e0008105003a00341d8838b29c602d437a9295076e00dc03282b50e8e272c410800708be12dc6f08d8d123e441c8768e1320b9001e00e800d076200040328747007e023c410929503a202fc0038449056a0454168834504f61bba003c105056a54f40fc8329021d000600a801d001a0edc01b8065022a023c15a8101000e004406580c90186000410980090052113c08b849102860fbc29185f9055e0d140c9802b065224940178131154a04b458b402f806e045404782b50132103c0f18aaa80570ad4015802f175636b40968da6805f103c6d58cb701a23462015c08f056a02dc0984029803a000410980070022030c08080cb001a019415a802905f604843198523066e06bc15791d9060e00fc36995450c0a19dc25992be805300240008007002200740328115056a0abc31581ef00560dfc0f2802925020012015c01d055e491401091d9056a03f405d8ca28053023c15a8ae515d500260008213000e0044064810501960074032800d076e120c08a82b501f6056476482af005e49148ec80550056070c4f587a7075e4cd47d54001800e004406180c90202032c00e800d076e00dc08a808f056a00a40ac8ec9055e00bc000844f087e045c24883ef06a21b4c1f3800900a50006082801d001a0ec41db8065022a0ad407d8001005627ac3d383af05b63eac80694d480570abc01b8115005500be1578115028e00dc15a812f13d600ae1a8834500a500a60038011002a0404082801d001a0ec41db803700ca023c15a80951b1a047ca9e83eb089e01ac171803f0da60dfc1578f15005237241b582fb068a04846b694db0c6500a608280fb065205ec4d6896f12c2017c12a85d902763cf2008c00d022a023c15a878f2a6e0ca40754007803a0ad4003802b00220784003801d056a04540158011014e1f442c28047011e1e3c00a8037059e01c4a148b832986242c32885cf00510046008803880570ad48cd8317298a073a008c01d001a0ad424886d3055e3c52003c101006e041404780cb0192001c008802b022e113c1688dbb02a63de2015c0070022005400e8065011e0ad401f86d3005e13cc40193b70592007c0df836a80230054082801d00ca00341db8483076203ec012862d00b614fa003c00d09220324082801501960074032800d076e120c1d882b50da600bc918844f0056011c01980250c5a001c81a90390d9a406a003c01d001a0ec400a862d076e001c86790d9129a426a003c01d00ca005400582e5001a0ec431683b729fe4c6c143890f000e00441d04039802a041400e800d07620edc00f81d306220652019c115056a4edc16481bf16d21f7c5b5402f802a007400683b7006e041407d8f79207a0b3c8659585100641ea015c0cb056a007436980c9001a0edc918844f008e00a46e4802a805304ac0978105003a00341db803d03fa00540328483076200dc2c780fb014e200c3e88025001618b40c98171037a1d5c3ac88650f0e00a4a7f802f0c620fec1f98e9108f100a686790d90052426c0558154805f176430994ff005e484430f8698805704bc082801d001a0edc01e8015022a007c01585d90066053c6d5402b803e041400e800d076e00f40fe806509060ec401b82b501f605644d2863106e2233c01587b504ae05c489d8e43014a41da019c115056a249400a801d001a0edc2c781050bb2182c09a811f134a00bc311861f0c42234421c8e94803f041400e8065001a0edc241953d07350056082801d00ca00341db8483076200dc08a808f056a01e400a803f003e0a640198077030e01ec78f863f00ba047c4d2804906e2113c3da804709e6)))) (q (q (ReplayFast.packedGroup 6 0x3b20e7c1af036e062c184824300020454083867300360dec08290ed1d7a124c18184f5089e02dc0898f871fce12840bd860d039d090e11f81b708fe08fc0db8493082a08fc66f8ae91bb62f72120c38506d904ee1bd8dc909e602d436e86af027606ac40f423f8916338c661423b83ea16ac18941a983520fba119cfb105c6418a118c5950fcd08be1a391d684530fac28941478292144a099c227016a033465a813306a6071c6418bd3026221d40a38dc4844f0d4c11781c717a611fc18183bf001e45a2092c195199a049200bc29d002e0fb4289814307d2102409842258bb205dc2ec81c5030a0582107c491020300ec2ec8002816f2ba4080841503390226243806e807700ec6a68089091e2c22044c08918220ca46a9803b091a3532044c089041e001a01dc0b7082a000a004c00900750576004815c80070024001402d801200b20d1c00903450246004809083f300240fc415980120562087c009021d01e6004807881f3002407c422380125502110c00908cd087e004891e837b00240de41bb801206ea0dbc009036d08760048946836b00240da41af801206ba06cc00901b1085e00485c6835b00240d641938012064a0c5c009031506260048188830f00240c341838012060a0b2c00902c9082e0048b0c828700240a141fd801246ca09ac009026907de00491ce83df00242d94131801204c2096c0090259038600480e083db00245ba41e980122bf20f0c0091a29075e0048cda817b002405e41cd80122cb20e5c009174907160048b268137002404d40998012026204ac00901290176004805c833b0024575417f801233820bcc00919d105de0048aaa807f002401f403d801200f20b4c00916c105860048b20827b00246d3413780122e7a078c0091759033e0048d0e8163002459740af801235e2054c0091b5102760048d1a811b00245d040618012364a028c06500a1015e004802d06f6038a028c44d027d01360bf93f9016202ba004c319009a014404e80a90b52168c2ce806503be1a7c067805702f246440b080610b56002404682fb116e17243bc879f28b206540f0400982f2168c158800880c302a40269191013a1a7c0ef80650b52018409e808d0552088c00240cf8c3202a614b804c813b1234026c04d019e01441588333069e0d1c0e381cd013a03c40038137043a02a40bb806108a2001423f81d6826f126c14e80611a5226e2078c34f066620ac0e2821d09360a744dc404d826e03540d58195019e0144158833304a2018402681ef01e205a414e81fd033a218408f953d0d9e0b3a09bc0d50356065406782b106660944030804d02d20a7422881f7033a0c947a1808d0551027604e84c511c2069c14d40f187da0352041c00f222e271c09b81ca807701e46358413014500962a8854903d1001e10b80251ee2082c02380071a1a087a003c0251ee23df400385bb0105001e003803b01e23cdc0128f711efa3dec30881ed0a92176c42387730dfe087e2288f7e83db0214399403b804a3dc401d91bd1e6d00ee10c80251ee2082c0328f7f1a1a3df42a8800703da07bc02383af036200ec1fe821e800f001c094c1df008d001e0128f7108a2088479b803b02523df42aa8f5904163dfc1d78d0d000d08867ac820b044234346d18f7e844300947b88083004a3dc4110822504663dfa112cf7d0b7a15442ed861123223dea110c20b1ef200947b8883d22764bf424f821f88763dda10bc02508a63dc2105c02504ba3dc2078c025237a3dc2041c22f1ee900967be81df06de00940789191010503c6012804b008e3dc40788f7f22be1ed43cb814f046208b429482eb10ea194c7b440f19b4600961058025010a082c0128f370eba352c05980471ee2154c1af80611e96020c03284431efe0ebc8af953b0f6a03c436993891ed1082e79b8f711b02011c2a9820b06ea4c143dc82d105b245947b480851eb24d7c30381310542048407f420b9e6e020c0328f7f1ee251a402340839e963dec2b9806104163dc42a986110da20cc41b88f370f762e4c116882f008e36046d1807905a23dfc04185d50475084e1a8849100a206da0a9c65f0dba054c3f942018df223520b9c16f040100262c180088107155c0b94035806a020a0c7c18f000904de182813683e307c4a2541e180a20f7a0a2c14503c108465bc943b08e60d048b140ff854603fa107c16f19b108363d38d6105c63eaa104c21f10f902266088081016d019e044822700cd081e30e891480030004170402d800200b20d1c001034502460008090810f000404341d78002075a100c00104d507f6000853c83f3000412541f780024a420f7c00105fd0496000812483db000490941e7800213aa004c009094d03e600080f883c3002444c41df800214020eac00129a1074e00083d4839f00043d841c3800223aa0a0c009028106fe00088f0837b00041ae41bb800224fa0dbc0010fad06d600088b4835f000452340d9800203620d6c001117906ae00083888227000408941a98012332a0d3c0090e6d06960048df283430004463419d800219520cac0012765064e0008a98831700045244189800218da0c3c0011431060e00082f283030004444417980120ba20b8c001281105b600085d282cb000445441638002201a0b0c0090719057e00488a082ab00049b04153801216820a8c00127a5) (ReplayFast.packedGroup 6 0x2c12c804f02aa03540a4861506a60d3c0078001059e042c21e8685028e07f40df841503ed013e020801700260852020c019026202140ef800b05460a840168201009e048407f8441060a04e40e384190082075425c808a8083242c0a7402d85f6001400040198632463c29481311b4608b48c8804b237a004c00c8149005a07240c0402d85420a8c021820310ea07c40b58505077e13a200cc3ef00b1004e0168019016a004c03493f900821ce409881a702be0a8402140518926006a009c06302620a8415180b503be1494003800f035606540098065290e0ebc00082fb02720c1c04584bb009d004e00c813107d6144c29280070546002c009838700a1018e0318525003204c415082a300160fac28983e903be1a1c0288065014e117c65a810880a30fa402883d10a2e4a54123815b01a215a4335866700e204cc1aa406380ea099c0ac806302620a8400c83eb0a26077c00781ad0306184408d83cf07a2004c0d280a100d60e4482e407580c6006409883eb0a261494007827f07d2077c0098051079e0f4428b92952ace091c0ad81a5127a2094050405181e60efc0a14013801e077c09882a10546002c00c83e907d6117c091804308e2004c02884b5079e1634041406382620a84151801903be0194031800f869e003a031c58300160fa41f580b5032a117c9708087252a17e201ed29502610066048813105420a8c03a80651b460e1c3c0815501aa077c0058cb5069e0d4c30a8001001e2f4c0318bf1000e208c00c821f01c6020401e4091812201d432f815501aa077c0058615069e0004107810a8123379403a408782460fd4021830b10e901ee00081e5065901de05a804b01a501d606a834f009901661a780d480a308d41df81c1036a0f3c0a1402d905a021a00cc10f0b2a087a007c04d0016003c30a92ed0242047400c8273004f0a840984019809a0d4c5e9800f001618540908155004e00649768065002e4904a2c82270c8e10c40b38144801f07442898001045a077c02c810b06a60144026835317a601940e38001002e0c0c23f8493130200b400783a9064e043c099945880b30d4c0ef848d0922042c028c10101f1013611681d10002005c0ef800b12620012005c1df00160d14116400b868e06ac028800b009a04c402c929503f1016602c8dc503f1016619d828505a90136098834506920004026815d021501361a280fe80170d141a48051068e013400580650c8200040d58f43010a04c407f810b11fa0162038c2112ae501660808c7518da028c00181ff053101461a3804d001603541a280010692124c02c804700e2122c0358323154e0142038c43d0acd01ae0328017014211347f28ffb1f5e3ca432c94f71f7202140ed4059868e013400583450692124c032800101aa01ac098924308120fac289807102b20284433849100b101c609f89b5154e088410d832301e901ae1a3834500d5016605080dd00b20002035c4930922122c048405985be232c4aa8327044a4172005c017068a000409883470692063c0d5800501fe3714241828d032a0ebc038806b001654f48059013023e086c8af91db05c6406c80487b5206e16f4890814d040e0912005c48300b20b14005915f05ca1ed480491210a9e339c31691db207d01660bd87a7041a0b8c80b8059047901ae1d780470f4e08340358fa30cb2153c11991db1f5901c61a28001075e0d1c14c807102de02b41a5816280e30d1c03c801700ce0d1400081310692063c0d5800501fe37141468071008e01ac5dd874d156101c600b832b00e2047c07e8bbb156210444db407189060b8c17281b32082406c1bc85bd04ea1ed202bcba9082a03c2016c0e319c6036407180cd018a04c494a80f7081201d41178dc48037006c0e2807102c201dc0bb802d01c613d402b83ef06a602c426486a907820d3c000834703d2124425581cd0ffa21cc8ea4077838a038c02b8077030a02c203bc4cb069237249d081e907820afa038c0e300360364184802c80c700048e584550215014e598922d1651004607180e919c600b4031805300e2004403d84cb03a601dc05d837b1b920d241e080d7095621fc91a407780c6014c0388011025a082494c407180e2137403180d480e30364016830901c5018e03184910149018e0718063014a01c4008830901b101c603880b700ee19cc031834f00020d4c05d864b00f604b435484c9012a21f440e955103b213f205bc47f01490256031807b06a602ec26486a9069e00048ea807080c7122c0524001847e000200dc48b0005000609880010036075c00080630822025200dc00102b2018c04a81b7252a202c1c2817f0036036c42984930339018e000817880470c0c003401b892206da000c00101b6124400080db091a06da000c2430002122c0884001836e11fc12181af036e062c184801b020a000403184cb0045018e0db81af06f600046e483c10486062c184801b020a018c40a87fd09560d2408b40638372008e1a981ba8003090c0838673035e06dc0c583090036041408a80010d52073c07680630bca17b401180c9252a10241c283c107a60af421280b703761a745b340b7836213d40a0890f1ff9018e0d781b703160c2400081150036041403184f51e0e124c2508205016d018e08a86a9020a018c0dd40ed848603b408a41cf848604540e780ed8bb2)) (q (ReplayFast.packedGroup 6 0x2e10c800303be00b4320800b063204c4007818d0322069c006835100321ca2006c001002a00340184027803a00040ef8004803b0c641318265000d005600e80030f9642ba002c003043200140328014803b0b4c16c80468007005c00182ef0c6a4a0416686410632086400e8493001e047c2bc8305060e010c11d849117a5007600182ef0c6a4a0432083190432007408f8579060a009c021401d806a53dc0018065003600a2006c00d29ed000e00181310432122c00681bd02ca00742048603076205b40fd85690351000e098800318d2002407c8229081100a60188493001d006e18c82190035005610c87cf17e1003e007801500562f1a00ac02f031a00a4019809302a2056407e85d90262060c9218599002900ce0c6815900562e3a014c18d030d003e916818706a248b4007802b1781003e0ac8029001e105407e4031806a2eda014c4f300620374017807b000200bc094802928a6003414c40318002197c09891f102a6000c38a8cd902c6077c1d7402f956200ae006803480530004010c12f064e04a200fc3b10262007694a81648037040c6fa4019800600360058491001a0d44249847f0032003c006801b003a00044108303082a0a7409d801f00210076006866924aa007200fc239011e37a404b401d803214343208013060604c408f802a8037124c00680130606006c248815906a20004105801d0c82495408f401d88fe006400d800f1042008c0228081007e0c9c3848303025e51ac02384cb08a64744030400d803211fc00784930922044c10b801d001a006c00f8031004207b402e813702d21aac0ab8357079a067c184808c80432d9c26788170d624e8491a80cf0612078200fc01f16ce206440a88170fea1ac4010809b007e038405e86730576169a010c4cf246a087200fc50d0311003600c84150032003c2498113003a17642078491042e143423f83030022007c018800d00aa012401c80cb0d56280401081c2801b17643a48599005e0c24006401f81861d2401b401d8032124410b800f08fe00ec019804100be00a4339801d081e030200ec491042e037c00f80310612031c2a5801c80830064248800f042e105401dc50d01e202740cb81e3015e088418481928067143400780570065008633985ed06b6164441387f9109a169c30b83850b1e23b200cc48b00420064248813c8033122c01081310606010401d85d900320ec494a84911b0e02e201dc0210076124424980528077008401d848b026201340be8001068a00c4025404d892202e2025c17d00020d440c940418076122c098804d187e0d24015c0310305008601d848b0096008402681588043012c015830300a204c42ec80210081012e015848b0262124c595834900620362015c68d0076122c23f800f02e6012c0338707005630bc61f867302ae0d44000812f00f6525c938864103322084619402b8e0e05cc2ca832900c6027c0159327025e013a033c0a9013205640be804e8097012c04c815900c70204194802280971c042ec804d0b2a0ca401181f3010201f432486430256012c04f404d8262024c6ad8413183230cc9218c2480970db429b85eb0bce17a43e4403b891600ea022c01b0102017201dc00f0076124c554403b801e01140e5847f173a2d1418180811bb62e9c011800f03962d140098323063a084c5b88ba91c5e176400c83d72a79003e1a981b10026005c0ef800b0262000c010830300ce0d3c00781d1009a001c032901302b2012c16282cf0b4a284c01d87bb0bb2203403484d880970a7c059875d062a0a0a01ac003026100c600983a2804b124c008402180960084001801723220c641df847f00d500860078021004a0fac03b4025809600840018031006a10240378025026900d6001848500d613c4036402580060084018828d2322005c0118b93008e00941808d8300c61ed43f287bb070a2e4c0239191009644946d1843905a243a486e8623021a00d42154063800600841469191002e008c5c98047004a0c043da91210096004c673907f00e2164c8928da30872018c840907906fa419a038c0030602004c011828d0f6a4484673907f0c220562012c013219a41d486780250f8501be24880028063005c8c88319077d008600b91911726012c18c8003002611fc1df806b00da0fbc062806f004200c40af822f1b8a0ab44b18b1903ea14a421a81eb024d008602580170632464400183bf08fe01b41f7806f00d6004c010822f01dd01be001847f00d6180c15294e500e632d2036c01302aa05c40d08ccd01dd01ae00981248077000c011828d0026433c83f90e70a9a50041bc40038006004c0fc8dc508124a548eb806f08e6052a001c0030076165434681ef002601b46e28143245a040403590e680db059c01d868d03de004c00c8f4311b20402035c3191ea9018e14f918f0166002c0ee806280d310540364063802614ac1158252809f0d44000403b863200ec246922d020207bc00c80dc8077068c00981310076197c1a8804f11b21c546e281e723e1013e01d83510cbe04c400981df005a05d46e28142807704040988143035a4a5418c8041007616041114041802654f201dc319020200640d680ab000600ec3818101091a368c06e8041167622cc60484dd18050106246848f069e0004570941a8033004c7aa8df08027004c00c804103be) (q (ReplayFast.packedGroup 3 0x4c07e80fb01ce028c2ca800f02de003424480e500fe0c7c178802321ce433402d85d71109003e03c80e70b2a1c2c0088329081e02fc23f803d048201fa003c00f02c631cc5668329000d005e24880f88003000400a80110926028a00ac01300150006005807902de003c00a801301ce16541948000802b004c24880a28027105403c400d86322e4cab3400b80162b542498c6e801703ac5e0816f0102066c003832918de124464c4005811204c2000c001207d000e1348001800a00041688026800300040018058800b003c001848f030d000e18c80030432005c0ef802d0c820194005801d023e006c00280132609) (ReplayFast.packedGroup 2 0x158005002a000400180fb06a60a6400b80e7014600840124003802a03f403c8001002e039c05183250b2a192c181869710da1df40018237023e04649d48230800300ac000800589161234002819b000d00160028008800300ac0008017003e07ba000c04f001601e400091bd002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34271 : (runProg 6 (evenMask 217) (s34271,get4 s34271 0) p34271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [27, 40] [30] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R Z7170 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4758 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,(R Z5256 u84 84),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6140,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z158,Z3880,(R Z7342 u92 92),Z158⟩,⟨(R Z1072 u86 86),Z4880,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5389 u38 38) u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3056 127),Z6420,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4213 u36 36) u84 84),(R Z7840 u118 118),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1364,(R Z5013 u36 36),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5622 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z6672,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4476 u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u106 Z1756 106),(R Z5156 u36 36),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2623 113),Z5828,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z6840,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,Z7199,(R u65 Z25 65)⟩,⟨Z882,(R Z4781 u84 84),Z882,Z882⟩,⟨Z2083,(R Z5286 u84 84),Z2083,Z2083⟩,⟨(R u49 Z2917 49),Z6196,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z194,Z4020,Z7453,Z194⟩,⟨(R u88 Z1161 88),Z4907,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2301,(R Z5417 u86 86),Z2301,Z2301⟩,⟨(R u108 Z3111 108),(R (R Z6488 u92 92) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4266 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5048,Z1404,Z1404⟩,⟨(R u49 Z2517 49),(R (R Z5755 u36 36) u38 38),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3351,(R Z6736 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),(R Z4584 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,Z5184,Z1812,Z1812⟩,⟨Z2681,Z5866,Z2681,Z2681⟩,⟨Z3575,(R Z6883 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3813,(R (R Z7236 u92 92) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨Z940,Z4812,Z940,Z940⟩,⟨(R u106 Z2167 106),(R Z5310 u84 84),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2965,Z6244,Z2965,Z2965⟩⟩,⟨⟨(R u70 Z275 70),(R Z4086 u38 38),Z7622,(R u70 Z275 70)⟩,⟨Z1260,(R Z4933 u84 84),Z1260,Z1260⟩,⟨Z2344,Z5530,Z2344,Z2344⟩,⟨Z3175,(R Z6564 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z492 106),(R Z4334 u38 38),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1492,(R Z5067 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z5779 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z6760,Z3417,Z3417⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z4678,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z1871,(R (R Z5204 u84 84) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2713 49),Z5968,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3642,Z7074,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7290 u118 118),(R u1 Z103 1)⟩,⟨Z984,Z4846,Z984,Z984⟩,⟨Z2189,(R Z5348 u86 86),Z2189,Z2189⟩,⟨(R u106 Z3005 106),Z6311,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4156 u38 38),(R Z7682 u92 92),(R u15 Z315 15)⟩,⟨Z1303,(R Z4969 u36 36),Z1303,Z1303⟩,⟨(R u106 Z2380 106),Z5574,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4412,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5099,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),(R Z5802 u38 38),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3462,Z6787,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z733 15),(R Z4735 u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1919,(R Z5233 u84 84),Z1919,Z1919⟩,⟨(R Z2778 u38 38),(R Z6023 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3694,(R Z7117 u92 92),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R Z7176 u92 92),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z5272 u36 36) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,Z6155,Z2860,Z2860⟩⟩,⟨⟨(R Z165 u36 36),Z3885,(R Z7411 u92 92),(R Z165 u36 36)⟩,⟨(R (R (R Z1097 u6 6) u24 24) u30 30),Z4891,(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨(R u108 Z2277 108),(R Z5396 u86 86),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3063 127),(R Z6444 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4222 u84 84),(R Z7852 u118 118),(R u1 Z411 1)⟩,⟨Z1383,(R Z5020 u36 36),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5668 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6695 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨Z1785,(R Z5161 u38 38),Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z5834,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3533,Z6852,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,Z7217,(R u65 Z29 65)⟩,⟨Z889,(R Z4786 u86 86),Z889,Z889⟩,⟨(R Z2105 u42 42),(R Z5290 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2929 49),Z6211,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4038,Z7475,(R u1 Z212 1)⟩,⟨Z1171,Z4917,Z1171,Z1171⟩,⟨Z2318,(R Z5469 u36 36),Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6536,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4296 u86 86),Z459,Z459⟩,⟨Z1414,Z5052,Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R (R Z5759 u36 36) u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z6744,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),(R Z4608 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z5189,Z1817,Z1817⟩,⟨Z2690,Z5870,Z2690,Z2690⟩,⟨Z3593,(R Z7041 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3820,(R Z7255 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z4818,Z963,Z963⟩,⟨(R u106 Z2172 106),(R Z5326 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2976,Z6256,Z2976,Z2976⟩⟩,⟨⟨(R u70 Z286 70),Z4116,(R Z7646 u92 92),(R u70 Z286 70)⟩,⟨Z1283,(R Z4938 u86 86),Z1283,Z1283⟩,⟨Z2351,(R Z5548 u36 36),Z2351,Z2351⟩,⟨Z3188,Z6572,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z501 106),Z4350,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5071 u84 84),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2542 49),(R Z5783 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,Z6764,Z3433,Z3433⟩⟩,⟨⟨(R u70 Z706 70),Z4704,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1894 u38 38),(R Z5209 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z5991,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,Z7097,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,Z7299,(R u65 Z117 65)⟩,⟨(R Z992 u24 24),(R Z4863 u36 36),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2212 u44 44),(R (R (R Z5373 u36 36) u38 38) u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3010 106),Z6327,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R Z7686 u92 92),(R u79 Z331 79)⟩,⟨(R Z1314 u30 30),Z4975,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2385 106),Z5581,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3239 63),Z6620,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4416,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5111,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u118 118),(R Z5807 u38 38),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3488,(R Z6806 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z738 15),(R Z4742 u38 38),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u70 Z1957 70),(R (R Z5238 u38 38) u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u63 Z2811 63),Z6103,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3701,Z7136,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,Z7184,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4768 u84 84) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z2039 40),(R (R Z5276 u36 36) u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2871 40),(R Z6164 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z178,Z3970,(R Z7425 u92 92),Z178⟩,⟨Z1148,Z4898,Z1148,Z1148⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5408 u86 86),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6461 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4244 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5026 u38 38),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2477 u44 44),Z5684,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,(R Z6704 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4557 u36 36),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1789 u36 36),Z5166,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2654,Z5853,Z2654,Z2654⟩,⟨Z3539,Z6862,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R Z7225 u118 118),(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4793 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u106 Z2113 106),(R Z5302 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2943 113),Z6223,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4054 u84 84),(R Z7574 u92 92),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z4921 u84 84) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2330,(R Z5478 u38 38),Z2330,Z2330⟩,⟨(R u127 Z3152 127),Z6547,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z473,(R Z4302 u86 86),Z473,Z473⟩,⟨(R Z1470 u30 30),Z5056,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),(R Z5764 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,Z6748,Z3393,Z3393⟩⟩,⟨⟨Z671,(R Z4617 u38 38),Z671,Z671⟩,⟨(R u108 Z1852 108),(R (R Z5194 u84 84) u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2697 u84 84),(R Z5906 u92 92),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3613,Z7050,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7264,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4823,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5332 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2988 u42 42),Z6280,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4126 u86 86),(R Z7651 u92 92),(R u70 Z295 70)⟩,⟨Z1288,(R Z4944 u86 86),Z1288,Z1288⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5555 u38 38),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3199 u30 30),Z6588,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z506,Z4358,Z506,Z506⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5079 u38 38) u86 86),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 Z2546 49),(R Z5787 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,Z6775,Z3439,Z3439⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z4716,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨Z1900,(R Z5220 u84 84),Z1900,Z1900⟩,⟨Z2755,Z5999,Z2755,Z2755⟩,⟨Z3665,Z7106,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7322,(R u65 Z128 65)⟩,⟨Z1026,(R Z4867 u36 36),Z1026,Z1026⟩,⟨(R u108 Z2219 108),(R (R Z5379 u36 36) u86 86),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3023 63),Z6339,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R Z7766 u118 118),(R u79 Z341 79)⟩,⟨Z1323,(R Z4981 u36 36),Z1323,Z1323⟩,⟨Z2389,(R Z5588 u36 36),Z2389,Z2389⟩,⟨(R u63 Z3247 63),Z6628,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,(R Z4432 u36 36),Z567,Z567⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5123,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2597 49),(R Z5811 u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z6819 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z4747,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z5245 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z6112,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3716,Z7148,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7189,(R u65 Z21 65)⟩,⟨Z864,(R (R Z4775 u38 38) u84 84),Z864,Z864⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5281 u38 38) u84 84),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u88 Z2892 88),Z6176,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z190 u84 84),Z4002,(R Z7431 u92 92),(R Z190 u84 84)⟩,⟨(R Z1154 u24 24),Z4902,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2288 108),(R Z5413 u86 86),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3096 u44 44),(R Z6479 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5033,Z1397,Z1397⟩,⟨(R u49 Z2511 49),Z5703,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z6712 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z4576 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,Z5170,Z1800,Z1800⟩,⟨(R Z2670 u36 36),Z5859,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,Z6878,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7230 u92 92),(R u1 Z39 1)⟩,⟨Z922,(R Z4798 u86 86),Z922,Z922⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5306 u84 84),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2953 113),(R Z6228 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4066,Z7593,(R u65 Z233 65)⟩,⟨Z1235,(R (R Z4928 u38 38) u84 84),Z1235,Z1235⟩,⟨Z2340,Z5508,Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z6559,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4312 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u94 Z1480 94),(R Z5061 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2533 113),(R Z5774 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3405,Z6754,Z3405,Z3405⟩⟩,⟨⟨(R Z693 u6 6),Z4637,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u108 Z1859 108),(R (R (R Z5199 u38 38) u84 84) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2701 49),Z5950,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3635,Z7064,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R Z7281 u118 118),(R u1 Z91 1)⟩,⟨Z974,(R Z4839 u36 36),Z974,Z974⟩,⟨(R u106 Z2180 106),(R Z5337 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2994 106),Z6291,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4136,(R (R Z7665 u92 92) u118 118),(R (R u70 Z299 70) u86 86)⟩,⟨Z1296,(R Z4950 u86 86),Z1296,Z1296⟩,⟨(R (R Z2374 u38 38) u42 42),Z5562,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u94 Z3210 94),(R Z6596 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4370,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5084 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5792 u38 38),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z6781 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z729 15),Z4728,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1911,(R Z5227 u84 84),Z1911,Z1911⟩,⟨Z2768,Z6015,Z2768,Z2768⟩,⟨Z3689,(R Z7112 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7337 u92 92),Z141⟩,⟨Z1048,(R Z4872 u38 38),Z1048,Z1048⟩,⟨Z2235,(R (R Z5385 u38 38) u86 86),Z2235,Z2235⟩,⟨(R u63 Z3035 63),(R Z6404 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z349,(R Z4200 u84 84),Z7804,Z349⟩,⟨Z1334,(R Z4993 u38 38),Z1334,Z1334⟩,⟨Z2398,(R Z5614 u36 36),Z2398,Z2398⟩,⟨(R u127 Z3257 127),Z6664,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z577,Z4458,Z577,Z577⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5149 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),(R Z5815 u38 38),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R Z6825 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z755 79),(R Z4752 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1983 40),(R Z5250 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2837 127),Z6131,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,Z7162,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7171,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z4759 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,(R (R (R Z5268 u36 36) u38 38) u84 84),Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6147,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z162,Z3881,Z7354,Z162⟩,⟨(R Z1074 u86 86),Z4881,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5393 u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3057 127),Z6428,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4214 u36 36) u84 84),(R Z7842 u118 118),(R u88 Z385 88)⟩,⟨Z1366,(R Z5017 u36 36),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5652,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z6691,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4480 u38 38),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1761,(R Z5157 u38 38),Z1761,Z1761⟩,⟨(R u113 Z2624 113),Z5829,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3527,Z6842,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7200 u118 118),(R u65 Z26 65)⟩,⟨Z886,(R Z4782 u84 84),Z886,Z886⟩,⟨Z2095,(R Z5287 u84 84),Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z6200,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4033,Z7465,(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R Z4912 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2302,Z5427,Z2302,Z2302⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6491 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4280 u38 38) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1408,Z5049,Z1408,Z1408⟩,⟨(R u49 Z2518 49),(R (R Z5756 u36 36) u38 38),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z6738,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R Z4588 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨Z2684,Z5867,Z2684,Z2684⟩,⟨Z3579,Z7037,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R Z7237 u92 92),(R u65 Z63 65)⟩,⟨Z941,Z4814,Z941,Z941⟩,⟨(R u106 Z2168 106),(R Z5311 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2966,(R Z6245 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u70 Z277 70),(R Z4088 u38 38),Z7629,(R u70 Z277 70)⟩,⟨Z1264,(R Z4934 u84 84),Z1264,Z1264⟩,⟨Z2345,(R (R Z5542 u36 36) u38 38),Z2345,Z2345⟩,⟨Z3177,Z6567,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z495 106),(R Z4336 u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1499 u95 95),(R Z5068 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2538 113),(R Z5780 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z6761,Z3418,Z3418⟩⟩,⟨⟨(R u70 Z702 70),Z4680,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1886,(R (R Z5205 u84 84) u86 86),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z5972,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z7291,(R u1 Z104 1)⟩,⟨Z985,Z4848,Z985,Z985⟩,⟨Z2203,(R Z5349 u86 86),Z2203,Z2203⟩,⟨Z3006,Z6316,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z318 15),Z4160,(R (R Z7683 u92 92) u118 118),(R u15 Z318 15)⟩,⟨Z1304,(R Z4970 u38 38),Z1304,Z1304⟩,⟨(R u106 Z2381 106),Z5575,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3235 63),Z6615,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4413,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5106 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z5803 u38 38),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,Z6789,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z734 15),Z4737,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1920,(R Z5234 u84 84),Z1920,Z1920⟩,⟨(R Z2779 u38 38),(R Z6024 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3696,Z7129,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,Z7178,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),(R (R Z5273 u36 36) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 Z2862 40),Z6156,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z166 u36 36),Z3886,Z7415,(R Z166 u36 36)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4893,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5403 u86 86),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3068,Z6448,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4236 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z5021 u38 38),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5669 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6696 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4512,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1786 u36 36),(R Z5162 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z5835,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3534,Z6857,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,Z7218,(R u65 Z30 65)⟩,⟨Z910,(R (R Z4789 u36 36) u86 86),Z910,Z910⟩,⟨(R Z2107 u42 42),(R Z5291 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2930 49),Z6212,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4040,Z7483,(R u1 Z213 1)⟩,⟨Z1174,Z4918,Z1174,Z1174⟩,⟨Z2319,(R Z5470 u36 36),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6537,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z460,(R Z4298 u86 86),Z460,Z460⟩,⟨Z1447,Z5053,Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R (R Z5760 u36 36) u38 38),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3361,Z6745,Z3361,Z3361⟩⟩,⟨⟨(R u79 Z659 79),(R Z4610 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 Z1846 108),Z5190,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2694,Z5871,Z2694,Z2694⟩,⟨Z3594,Z7043,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,Z7256,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z964 u84 84),Z4820,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5327 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2978,Z6260,Z2978,Z2978⟩⟩,⟨⟨(R u70 Z288 70),Z4120,(R Z7648 u92 92),(R u70 Z288 70)⟩,⟨Z1285,(R Z4939 u86 86),Z1285,Z1285⟩,⟨Z2352,(R Z5549 u36 36),Z2352,Z2352⟩,⟨Z3189,Z6579,Z3189,Z3189⟩⟩,⟨⟨(R u106 Z503 106),Z4352,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1532 94),(R Z5072 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2543 49),(R Z5784 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z6767 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u94 Z707 94),Z4708,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1896 u38 38),(R Z5214 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z5992,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,Z7098,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,Z7303,(R u65 Z118 65)⟩,⟨(R Z995 u24 24),(R Z4864 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2214 u44 44),(R (R Z5374 u36 36) u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3011 106),Z6328,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4180,(R (R Z7687 u92 92) u118 118),(R u79 Z334 79)⟩,⟨(R u94 Z1319 94),Z4976,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u106 Z2386 106),Z5582,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3241 63),(R Z6623 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4420,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5112,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z5808 u38 38),Z2594,Z2594⟩,⟨Z3489,Z6808,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z739 15),Z4743,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u70 Z1959 70),(R Z5239 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u63 Z2814 63),Z6104,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,Z7141,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7185,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4770 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2040 40),(R (R Z5277 u38 38) u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2873 40),Z6167,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z185,(R Z3982 u84 84),(R Z7426 u92 92),Z185⟩,⟨(R Z1150 u24 24),Z4899,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5409 u86 86),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3093,(R Z6464 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z429,(R Z4246 u84 84),Z429,Z429⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5027 u38 38),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5685,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3320,Z6707,Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4560 u36 36),Z618,Z618⟩,⟨Z1796,Z5167,Z1796,Z1796⟩,⟨Z2656,Z5854,Z2656,Z2656⟩,⟨Z3540,Z6870,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z7226,Z35⟩,⟨(R Z914 u84 84),(R Z4795 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u106 Z2115 106),(R Z5303 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2946 113),Z6224,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4058 u86 86),(R Z7575 u92 92),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1218 88),(R Z4923 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2331,Z5486,Z2331,Z2331⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4306 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1471 u30 30),(R (R Z5057 u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),(R Z5765 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z6749,Z3395,Z3395⟩⟩,⟨⟨Z678,(R Z4620 u38 38),Z678,Z678⟩,⟨(R u108 Z1853 108),(R (R Z5195 u84 84) u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2698 u84 84),Z5918,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3620,(R Z7051 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7268,(R u65 Z71 65)⟩,⟨Z969,Z4824,Z969,Z969⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5334 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2989 u42 42),Z6284,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4128 u86 86),(R Z7656 u92 92),(R (R u70 Z296 70) u86 86)⟩,⟨Z1290,(R Z4947 u86 86),Z1290,Z1290⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5556 u38 38),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3200 u30 30),Z6591,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5080 u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2547 49),(R Z5788 u36 36),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z6776,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z726 15),Z4718,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1901,(R Z5222 u84 84),Z1901,Z1901⟩,⟨Z2757,Z6000,Z2757,Z2757⟩,⟨Z3666,(R Z7108 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7331,(R u65 Z129 65)⟩,⟨Z1027,(R Z4868 u38 38),Z1027,Z1027⟩,⟨(R u108 Z2223 108),(R (R Z5380 u36 36) u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),Z6340,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4190 u84 84) u86 86),Z7767,(R u79 Z343 79)⟩,⟨Z1324,(R Z4982 u38 38),Z1324,Z1324⟩,⟨(R u106 Z2391 106),(R (R Z5608 u36 36) u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3253 127),Z6659,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z568,(R Z4436 u38 38),Z568,Z568⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5124,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R Z5812 u38 38),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z6820 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),Z4748,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1978 40),(R Z5246 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2826 63),Z6120,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7151,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7190 u92 92),(R u65 Z22 65)⟩,⟨Z875,(R Z4776 u84 84),Z875,Z875⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5282 u38 38) u84 84),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),Z6184,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4012 u36 36),(R (R Z7432 u92 92) u118 118),(R Z191 u84 84)⟩,⟨(R u88 Z1156 88),Z4903,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2293 108),(R Z5414 u86 86),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3097 u44 44),(R Z6480 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,Z5034,Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z5706,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R Z4577 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,Z5171,Z1808,Z1808⟩,⟨(R Z2671 u36 36),Z5863,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R Z6879 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7232 u92 92),(R u1 Z43 1)⟩,⟨Z923,Z4799,Z923,Z923⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5307 u84 84),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2955 113),Z6231,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4068,Z7596,(R u65 Z237 65)⟩,⟨Z1236,(R Z4929 u84 84),Z1236,Z1236⟩,⟨Z2341,(R Z5511 u36 36),Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6560,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z486,Z4314,Z486,Z486⟩,⟨(R u94 Z1481 94),(R (R Z5063 u36 36) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2534 113),(R Z5775 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3408,Z6755,Z3408,Z3408⟩⟩,⟨⟨(R Z694 u30 30),Z4638,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1860,(R (R Z5200 u84 84) u86 86),Z1860,Z1860⟩,⟨(R u49 Z2706 49),Z5960,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,Z7067,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z7287,(R u1 Z92 1)⟩,⟨Z978,(R Z4840 u38 38),Z978,Z978⟩,⟨(R u106 Z2181 106),(R Z5338 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2995,Z6292,Z2995,Z2995⟩⟩,⟨⟨Z300,Z4140,(R Z7666 u92 92),Z300⟩,⟨Z1297,(R Z4957 u38 38),Z1297,Z1297⟩,⟨(R u106 Z2375 106),Z5563,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u94 Z3213 94),Z6599,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4374,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5085 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z5793 u38 38),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z6783,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z5230 u84 84),Z1912,Z1912⟩,⟨(R Z2774 u38 38),Z6016,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3690,(R Z7114 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z147,Z3877,(R Z7339 u92 92),Z147⟩,⟨Z1063,(R Z4873 u38 38),Z1063,Z1063⟩,⟨Z2241,(R (R Z5386 u38 38) u86 86),Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6411,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R Z4202 u84 84),(R Z7813 u118 118),Z353⟩,⟨(R Z1338 u92 92),Z4998,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2401,(R Z5615 u36 36),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z6667 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,Z4462,Z579,Z579⟩,⟨(R u106 Z1749 106),(R Z5152 u36 36),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2619,(R Z5816 u38 38),Z2619,Z2619⟩,⟨Z3512,(R Z6826 u92 92),Z3512,Z3512⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4753,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u40 Z1984 40),(R Z5253 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2840 127),Z6132,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,Z7167,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R Z7172 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4760,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),(R (R Z5269 u36 36) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6148,Z2855,Z2855⟩⟩,⟨⟨(R Z163 u36 36),Z3882,Z7392,(R Z163 u36 36)⟩,⟨Z1075,Z4882,Z1075,Z1075⟩,⟨(R u108 Z2273 108),(R Z5394 u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3061 127),Z6436,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4216 u36 36) u84 84),(R Z7849 u118 118),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1381,(R Z5018 u36 36),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5663 u36 36) u38 38),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6692,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4496,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1765,(R Z5159 u38 38),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z5830,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,Z6845,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3769,Z7201,(R u65 Z27 65)⟩,⟨Z887,(R Z4783 u84 84),Z887,Z887⟩,⟨Z2096,(R Z5288 u84 84),Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z6203,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4034,(R Z7466 u118 118),(R u1 Z207 1)⟩,⟨(R u88 Z1165 88),Z4913,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2313,Z5429,Z2313,Z2313⟩,⟨Z3124,(R Z6492 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4290 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,Z5050,Z1409,Z1409⟩,⟨(R u49 Z2520 49),(R (R Z5757 u36 36) u38 38),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3355,Z6739,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z648 79),(R Z4600 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,Z5187,Z1814,Z1814⟩,⟨Z2685,Z5868,Z2685,Z2685⟩,⟨Z3589,Z7038,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,Z7253,(R u65 Z64 65)⟩,⟨Z943,(R Z4816 u36 36),Z943,Z943⟩,⟨(R u106 Z2169 106),(R Z5312 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2969,(R Z6248 u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u70 Z282 70),Z4108,Z7631,(R u70 Z282 70)⟩,⟨Z1273,(R Z4935 u84 84),Z1273,Z1273⟩,⟨Z2347,(R Z5543 u36 36),Z2347,Z2347⟩,⟨Z3182,Z6568,Z3182,Z3182⟩⟩,⟨⟨(R u106 Z498 106),Z4338,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5069 u84 84),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2540 113),(R Z5781 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z6762 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z703 94),Z4692,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1892 u38 38),(R (R Z5206 u84 84) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z5980,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7081,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R Z7292 u118 118),(R u65 Z115 65)⟩,⟨Z986,(R (R Z4859 u36 36) u38 38),Z986,Z986⟩,⟨Z2204,(R Z5350 u86 86),Z2204,Z2204⟩,⟨(R u106 Z3007 106),Z6319,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R Z7684 u92 92),(R u15 Z320 15)⟩,⟨Z1308,Z4971,Z1308,Z1308⟩,⟨Z2382,Z5577,Z2382,Z2382⟩,⟨(R u63 Z3237 63),Z6616,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4414,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5107,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),(R Z5804 u38 38),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,Z6790,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z736 15),Z4739,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1922,(R Z5235 u84 84),Z1922,Z1922⟩,⟨Z2806,Z6027,Z2806,Z2806⟩,⟨Z3697,Z7133,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,Z7179,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4766,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R (R Z5274 u36 36) u84 84),Z2029,Z2029⟩,⟨(R u40 Z2865 40),Z6160,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z167 u36 36),Z3902,Z7422,(R Z167 u36 36)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5405 u86 86),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3071,(R Z6456 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4238 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5024 u38 38),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2454,(R Z5676 u38 38),Z2454,Z2454⟩,⟨Z3317,Z6700,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4554 u36 36) u38 38),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1787 u36 36),(R Z5163 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z5836,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z6859,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z7223,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4790 u38 38) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2108 u42 42),(R Z5298 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),Z6219,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z218 u6 6),Z4048,(R Z7484 u118 118),(R Z218 u6 6)⟩,⟨(R Z1181 u95 95),Z4919,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2326,(R Z5472 u36 36),Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6539,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z470,(R Z4300 u86 86),Z470,Z470⟩,⟨(R Z1468 u30 30),Z5054,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2527 113),(R Z5762 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3365,(R Z6746 u118 118),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z660 79),(R Z4612 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1847,Z5191,Z1847,Z1847⟩,⟨(R Z2695 u84 84),Z5872,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3595,Z7044,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3826,Z7261,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z965 u84 84),Z4821,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5330 u36 36) u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2980,Z6264,Z2980,Z2980⟩⟩,⟨⟨(R u70 Z291 70),(R Z4122 u84 84),(R Z7649 u92 92),(R u70 Z291 70)⟩,⟨Z1286,(R (R Z4942 u36 36) u86 86),Z1286,Z1286⟩,⟨Z2358,(R Z5551 u38 38),Z2358,Z2358⟩,⟨Z3191,Z6580,Z3191,Z3191⟩⟩,⟨⟨(R u106 Z504 106),Z4354,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 Z1536 94),(R Z5073 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2544 49),(R Z5785 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,Z6769,Z3436,Z3436⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z4710,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z1897,(R Z5218 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z5995,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7104,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,Z7304,(R u65 Z126 65)⟩,⟨Z1023,(R Z4865 u36 36),Z1023,Z1023⟩,⟨Z2215,(R (R Z5377 u36 36) u86 86),Z2215,Z2215⟩,⟨Z3013,Z6335,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z335 79),Z4184,(R Z7764 u118 118),(R u79 Z335 79)⟩,⟨(R u94 Z1320 94),Z4977,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u106 Z2387 106),Z5584,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3242 63),(R Z6624 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z562,Z4422,Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5113,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z5809 u38 38),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3491,Z6814,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),Z4745,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u70 Z1968 70),(R Z5243 u84 84),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u63 Z2815 63),Z6108,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R Z7143 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7186 u118 118),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4771 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2050 40),(R (R Z5279 u38 38) u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2876 40),Z6168,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3986 u86 86),(R Z7428 u92 92),(R Z188 u84 84)⟩,⟨(R Z1151 u24 24),Z4900,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5411 u86 86),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6469 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4248 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1393 u95 95),(R Z5028 u38 38),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2509 49),Z5699,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z620 15),(R Z4572 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1797,Z5168,Z1797,Z1797⟩,⟨Z2665,Z5857,Z2665,Z2665⟩,⟨Z3542,(R Z6872 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7228 u92 92),(R u1 Z37 1)⟩,⟨(R Z915 u86 86),(R Z4796 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z2116 106),(R Z5304 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2947 113),(R Z6225 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4060 u86 86),(R (R Z7576 u92 92) u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4924 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2338,Z5499,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6555,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4308 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1478 94),(R Z5058 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2531 113),(R Z5766 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z6751,Z3397,Z3397⟩⟩,⟨⟨Z684,Z4634,Z684,Z684⟩,⟨Z1854,(R (R Z5196 u84 84) u86 86),Z1854,Z1854⟩,⟨(R Z2699 u84 84),Z5922,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3632,Z7052,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z7271,Z88⟩,⟨Z972,Z4825,Z972,Z972⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5335 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2990 u42 42),(R Z6287 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4130,(R Z7657 u92 92),(R (R u70 Z297 70) u86 86)⟩,⟨Z1291,(R Z4948 u86 86),Z1291,Z1291⟩,⟨(R Z2372 u38 38),(R Z5557 u38 38),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3201 u30 30),Z6592,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5082 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2548 49),(R Z5790 u38 38),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z6777 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,(R (R Z5225 u36 36) u84 84),Z1905,Z1905⟩,⟨Z2762,Z6007,Z2762,Z2762⟩,⟨Z3668,(R Z7109 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7333 u92 92),(R u65 Z130 65)⟩,⟨Z1045,(R Z4870 u38 38),Z1045,Z1045⟩,⟨(R u108 Z2224 108),(R (R Z5381 u36 36) u86 86),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3025 63),(R Z6343 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),(R Z7768 u118 118),(R u79 Z344 79)⟩,⟨(R u94 Z1331 94),Z4989,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u106 Z2392 106),(R Z5612 u36 36),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3254 127),Z6660,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,Z4448,Z573,Z573⟩,⟨(R (R Z1735 u36 36) u38 38),Z5135,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2606 49),(R Z5813 u38 38),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3498,(R Z6821 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4749,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1980 40),(R (R Z5248 u36 36) u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2829,(R Z6123 u92 92),Z2829,Z2829⟩,⟨Z3719,Z7159,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7194,(R u65 Z23 65)⟩,⟨Z876,(R Z4779 u84 84),Z876,Z876⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z5283 u38 38) u84 84),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2912,(R Z6188 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R Z192 u84 84),(R Z4016 u38 38),(R Z7433 u92 92),(R Z192 u84 84)⟩,⟨(R u88 Z1158 88),(R Z4904 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2295,(R Z5415 u86 86),Z2295,Z2295⟩,⟨(R u108 Z3100 108),(R Z6484 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4260 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5035,Z1402,Z1402⟩,⟨(R u49 Z2515 49),Z5707,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z6732,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z632 15),(R Z4578 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1809,Z5179,Z1809,Z1809⟩,⟨Z2678,Z5864,Z2678,Z2678⟩,⟨Z3564,Z6880,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7234 u92 92),(R u1 Z44 1)⟩,⟨Z924,(R Z4803 u36 36),Z924,Z924⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5308 u84 84),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2956 113),Z6232,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4070,Z7604,(R u65 Z238 65)⟩,⟨Z1257,(R Z4931 u84 84),Z1257,Z1257⟩,⟨Z2342,(R Z5512 u38 38),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6561 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z488,Z4318,Z488,Z488⟩,⟨(R u94 Z1482 94),(R (R Z5064 u38 38) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2535 113),(R Z5776 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z6756,Z3412,Z3412⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4648,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u108 Z1864 108),(R (R Z5202 u84 84) u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2707 49),Z5963,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7069,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R Z7288 u118 118),(R u1 Z100 1)⟩,⟨Z979,Z4841,Z979,Z979⟩,⟨(R u106 Z2182 106),(R (R Z5342 u36 36) u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2997 106),Z6300,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4144,(R Z7675 u92 92),(R u15 Z308 15)⟩,⟨Z1298,Z4962,Z1298,Z1298⟩,⟨Z2376,Z5564,Z2376,Z2376⟩,⟨(R (R Z3224 u118 118) u128 128),Z6600,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4388 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1659,(R Z5086 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z5794 u38 38),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,Z6784,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),Z4733,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,(R Z5231 u84 84),Z1913,Z1913⟩,⟨(R Z2776 u38 38),Z6019,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3691,(R Z7115 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z149,Z3878,(R Z7340 u92 92),Z149⟩,⟨(R Z1070 u86 86),(R Z4874 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5387 u38 38) u86 86),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3050 127),Z6412,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4204 u84 84),(R Z7817 u118 118),(R u40 Z360 40)⟩,⟨Z1341,Z4999,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5616 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6668 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,Z4466,Z586,Z586⟩,⟨Z1750,(R Z5153 u36 36),Z1750,Z1750⟩,⟨(R u113 Z2621 113),Z5823,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3515,(R (R Z6827 u92 92) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z759 15),Z4754,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1993,(R Z5254 u84 84),Z1993,Z1993⟩,⟨(R u127 Z2841 127),Z6136,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3733,(R Z7168 u118 118),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,Z7173,(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4762,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),(R (R Z5271 u36 36) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,Z6153,Z2859,Z2859⟩⟩,⟨⟨(R Z164 u36 36),Z3883,(R Z7395 u118 118),(R Z164 u36 36)⟩,⟨Z1083,Z4890,Z1083,Z1083⟩,⟨(R u108 Z2275 108),(R Z5395 u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3062 127),Z6440,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R (R Z4218 u38 38) u84 84),(R Z7851 u118 118),Z406⟩,⟨Z1382,(R Z5019 u36 36),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5664 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6693 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4502,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1782,(R Z5160 u38 38),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z5833,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3531,(R Z6846 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3771,(R Z7215 u92 92),(R u65 Z28 65)⟩,⟨Z888,(R Z4785 u86 86),Z888,Z888⟩,⟨(R Z2104 u42 42),(R Z5289 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2926 49),Z6204,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4036,Z7467,(R u1 Z211 1)⟩,⟨Z1167,Z4916,Z1167,Z1167⟩,⟨Z2316,(R (R Z5464 u36 36) u38 38),Z2316,Z2316⟩,⟨(R u63 Z3125 63),Z6535,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,(R Z4294 u86 86),Z455,Z455⟩,⟨Z1410,Z5051,Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R (R Z5758 u36 36) u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z6740,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),(R Z4604 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,Z5188,Z1815,Z1815⟩,⟨Z2687,Z5869,Z2687,Z2687⟩,⟨Z3591,Z7040,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,Z7254,(R u65 Z65 65)⟩,⟨Z961,(R Z4817 u38 38),Z961,Z961⟩,⟨(R u106 Z2171 106),(R (R Z5317 u36 36) u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2972,Z6255,Z2972,Z2972⟩⟩,⟨⟨(R u70 Z284 70),Z4112,(R Z7632 u118 118),(R u70 Z284 70)⟩,⟨Z1282,(R Z4936 u84 84),Z1282,Z1282⟩,⟨Z2348,(R Z5547 u36 36),Z2348,Z2348⟩,⟨Z3183,Z6571,Z3183,Z3183⟩⟩,⟨⟨(R u106 Z500 106),Z4346,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5070 u84 84),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2541,(R Z5782 u36 36),Z2541,Z2541⟩,⟨Z3432,Z6763,Z3432,Z3432⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4696,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R Z1893 u38 38),(R (R Z5207 u84 84) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R Z5984 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R Z7095 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R Z7295 u92 92),(R u65 Z116 65)⟩,⟨Z990,(R Z4860 u36 36),Z990,Z990⟩,⟨(R Z2210 u44 44),(R Z5360 u86 86),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3008 106),Z6320,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4172,(R (R Z7685 u92 92) u118 118),(R u79 Z328 79)⟩,⟨(R Z1311 u30 30),Z4974,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2383,Z5579,Z2383,Z2383⟩,⟨(R u63 Z3238 63),Z6619,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4415,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5110,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R Z5805 u38 38),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,Z6792,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),(R Z4741 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R (R Z5237 u36 36) u84 84),Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6028,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3699,(R Z7135 u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,Z7182,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4767,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2038 40),(R (R Z5275 u36 36) u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2870,(R Z6163 u118 118),Z2870,Z2870⟩⟩,⟨⟨Z172,(R Z3938 u38 38),(R Z7424 u92 92),Z172⟩,⟨Z1141,Z4897,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5406 u86 86),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3086,(R Z6460 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z421 1),(R Z4240 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5025 u38 38),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u40 Z2468 40),(R Z5677 u38 38),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3318,(R Z6703 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4556 u36 36) u38 38),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1788 u36 36),(R Z5164 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z5837,Z2647,Z2647⟩,⟨Z3538,(R Z6861 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,Z7224,(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4791 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u106 Z2110 106),(R Z5299 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),Z6220,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4052,(R Z7568 u92 92),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4920,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2329,(R Z5477 u38 38),Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z6540,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z471,(R Z4301 u86 86),Z471,Z471⟩,⟨(R Z1469 u30 30),Z5055,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2528 113),(R Z5763 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,Z6747,Z3392,Z3392⟩⟩,⟨⟨Z669,(R Z4616 u38 38),Z669,Z669⟩,⟨Z1848,Z5192,Z1848,Z1848⟩,⟨(R Z2696 u84 84),Z5890,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3596,Z7049,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7263 u118 118),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4822,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5331 u38 38) u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2986 u42 42),Z6272,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4124 u84 84),(R (R Z7650 u92 92) u118 118),(R (R u70 Z294 70) u86 86)⟩,⟨Z1287,(R (R Z4943 u38 38) u86 86),Z1287,Z1287⟩,⟨Z2364,(R Z5554 u38 38),Z2364,Z2364⟩,⟨Z3194,Z6587,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z505 106),Z4356,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R (R Z5078 u36 36) u86 86),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2545 49),(R Z5786 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z6773,Z3437,Z3437⟩⟩,⟨⟨(R u70 Z715 70),Z4712,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1899,(R Z5219 u84 84),Z1899,Z1899⟩,⟨(R Z2750 u118 118),Z5996,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3663,(R Z7105 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7320 u92 92),(R u65 Z127 65)⟩,⟨Z1025,(R Z4866 u36 36),Z1025,Z1025⟩,⟨(R u108 Z2217 108),(R (R Z5378 u36 36) u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z6336,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4185,Z7765,(R u79 Z340 79)⟩,⟨(R u94 Z1321 94),Z4978,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2388,Z5586,Z2388,Z2388⟩,⟨(R u63 Z3244 63),Z6627,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z565,(R Z4430 u36 36),Z565,Z565⟩,⟨Z1712,(R Z5117 u36 36),Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R Z5810 u38 38),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z6817,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),Z4746,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5244 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2820 63),Z6111,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3706,Z7144,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7187,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4774 u36 36) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5280 u38 38) u84 84),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R Z2881 u24 24),Z6172,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z189,Z3990,(R Z7430 u92 92),Z189⟩,⟨(R Z1153 u24 24),Z4901,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2286 108),(R Z5412 u86 86),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3095 u44 44),(R Z6472 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4252 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,Z5032,Z1396,Z1396⟩,⟨(R u49 Z2510 49),Z5700,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6711 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R Z4574 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1798,Z5169,Z1798,Z1798⟩,⟨(R Z2668 u36 36),Z5858,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3553,Z6873,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R Z7229 u92 92),(R u1 Z38 1)⟩,⟨Z917,(R Z4797 u86 86),Z917,Z917⟩,⟨Z2135,(R Z5305 u84 84),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6227 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R Z7577 u92 92),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4927 u36 36) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2339,Z5504,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6556,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4310 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1479 94),(R Z5060 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2532 113),(R Z5767 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3401,(R Z6752 u92 92),Z3401,Z3401⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z4636,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u108 Z1858 108),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2700,Z5942,Z2700,Z2700⟩,⟨Z3633,(R Z7056 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,Z7279,(R u1 Z89 1)⟩,⟨Z973,(R Z4829 u38 38),Z973,Z973⟩,⟨(R u106 Z2179 106),(R Z5336 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2991 u42 42),(R Z6288 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4132,(R (R Z7658 u92 92) u118 118),(R (R u70 Z298 70) u86 86)⟩,⟨Z1292,(R Z4949 u86 86),Z1292,Z1292⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5558 u38 38),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3203 u30 30),(R Z6595 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5083 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5791 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,Z6778,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z728 15),Z4724,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1906,(R (R Z5226 u38 38) u84 84),Z1906,Z1906⟩,⟨Z2764,Z6008,Z2764,Z2764⟩,⟨Z3670,(R Z7110 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,Z3875,(R Z7335 u92 92),Z139⟩,⟨Z1046,(R Z4871 u38 38),Z1046,Z1046⟩,⟨(R u108 Z2225 108),(R (R Z5382 u38 38) u86 86),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3030 63),Z6347,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4198 u84 84),(R Z7792 u118 118),(R u79 Z346 79)⟩,⟨(R u94 Z1332 94),Z4990,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u106 Z2393 106),(R Z5613 u36 36),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3255 127),Z6663,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z576,Z4456,Z576,Z576⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5148 u36 36) u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2608 49),(R Z5814 u38 38),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3505,(R Z6823 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),Z4750,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1981 40),(R (R Z5249 u38 38) u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z2834 127),(R Z6124 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3721,(R Z7161 u118 118),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7198,(R u65 Z24 65)⟩,⟨Z881,(R Z4780 u84 84),Z881,Z881⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5284 u38 38) u84 84),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u49 Z2914 49),Z6195,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4018,Z7445,(R Z193 u84 84)⟩,⟨(R u88 Z1159 88),(R Z4905 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2300,(R Z5416 u86 86),Z2300,Z2300⟩,⟨(R u108 Z3105 108),(R (R Z6487 u92 92) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4262 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5047,Z1403,Z1403⟩,⟨(R u49 Z2516 49),(R (R Z5753 u36 36) u38 38),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3328,Z6735,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z4580 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1810,Z5180,Z1810,Z1810⟩,⟨Z2679,Z5865,Z2679,Z2679⟩,⟨Z3572,(R Z6881 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R Z7235 u92 92),(R u1 Z45 1)⟩,⟨Z926,(R Z4804 u38 38),Z926,Z926⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5309 u84 84),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2958 113),Z6236,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4074,Z7611,(R u65 Z239 65)⟩,⟨Z1259,(R Z4932 u84 84),Z1259,Z1259⟩,⟨Z2343,Z5519,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6563 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4322,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u94 Z1483 94),(R Z5065 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2536 113),(R Z5778 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,Z6758,Z3413,Z3413⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z4676,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R Z1867 u104 104),(R (R Z5203 u84 84) u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2712 49),Z5964,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,(R Z7070 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,Z7289,(R u1 Z101 1)⟩,⟨Z980,Z4844,Z980,Z980⟩,⟨(R u106 Z2187 106),(R Z5344 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3003 106),(R Z6304 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4152 u36 36),(R (R Z7676 u92 92) u118 118),(R u15 Z309 15)⟩,⟨Z1302,Z4966,Z1302,Z1302⟩,⟨(R u106 Z2379 106),Z5573,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3232 63),Z6607,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4404,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5795 u38 38),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z6785,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R Z4734 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,(R Z5232 u84 84),Z1918,Z1918⟩,⟨(R Z2777 u38 38),Z6020,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3692,(R (R Z7116 u92 92) u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z155,Z3879,(R (R Z7341 u92 92) u118 118),Z155⟩,⟨(R Z1071 u86 86),(R Z4875 u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5388 u38 38) u86 86),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3051 127),Z6416,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4206 u84 84),(R Z7838 u118 118),(R (R Z374 u6 6) u24 24)⟩,⟨Z1343,(R (R Z5012 u36 36) u38 38),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5621 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6671,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R Z587 u44 44),Z4468,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u106 Z1755 106),(R Z5154 u36 36),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2622 113),Z5824,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z6828 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),Z4756,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,(R Z5255 u84 84),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6139,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,Z7169,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34271 ok34271)
