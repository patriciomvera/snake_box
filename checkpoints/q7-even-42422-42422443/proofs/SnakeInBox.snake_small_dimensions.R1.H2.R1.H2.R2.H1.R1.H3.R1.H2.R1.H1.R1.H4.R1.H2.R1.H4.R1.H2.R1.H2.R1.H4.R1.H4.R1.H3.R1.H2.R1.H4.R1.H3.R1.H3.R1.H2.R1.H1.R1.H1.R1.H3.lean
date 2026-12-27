import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 9002902902068126203924) (lf 57349)) (node (lf 417827) (lf 85769423388688) (lf 9002956974950468698186) (lf 417827)) (node (lf 8781650092566125297862) (lf 1135024762163740744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028083) (lf 122609641062482) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 40133852274697) (lf 119857706909712) (lf 129749620326436) (lf 40133852274697)) (node (lf 1482805) (lf 918833285130780696) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 1004410478170505224) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 1062924286098178056) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 100066497314862) (lf 8707908129171172032550) (lf 3422724115)) (node (lf 136351858475188) (lf 981870486714122268) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 1044916484390510612) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9002902895471056437256) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 123156241842248) (lf 1044942872669356092) (lf 12550627475)) (node (lf 1035941177349128326) (lf 837768491569725492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 122609506598962) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 9002920912068589207564) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3539313) (lf 1062930883168403476) (lf 1597575)) (node (lf 1035927981061849222) (lf 1008905279020367888) (lf 1099008065410072684) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 9298122895628379537484) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 129749620613212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 100066497314840) (lf 945866977925742628) (lf 10403029131)) (node (lf 64325255864341) (lf 123151745351704) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492374438441861148) (lf 1099000913752653832) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672121417788) (lf 765686707470549000) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944596496403) (lf 10939662382) (lf 8560118010396182773810) (lf 15944596496403)) (node (lf 33539064504349) (lf 963856089681149980) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 122608834625572) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 1098953083654471688) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 1117005970372755534) (lf 127550328897596) (lf 33537050976269)) (node (lf 99740291179273090748661770) (lf 9298077846437966217268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 107758515421244) (lf 15906676941) (lf 15906676941)) (node (lf 3227975) (lf 81367887282196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 93462515236900) (lf 4630683653)) (node (lf 32438747488267) (lf 1135019264605519888) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007189) (lf 9298140915524447191126) (lf 2007189) (lf 2007189)) (node (lf 66528306077753) (lf 7748263089678137262088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797112474236461060) (lf 7516741656) (lf 134148203970596) (lf 9887797112474236461060)) (node (lf 1499191) (lf 1135026961187029016) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 114358605307916) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974943) (lf 828737102253850632) (lf 974943) (lf 974943))) (node (node (lf 1677910023) (lf 1135006073083625524) (lf 1098992670234017842) (lf 1677910023)) (node (lf 565315) (lf 1135006070465789998) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1004396186532397094) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 76971988254732) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 1135026965952036954) (lf 114362363379780) (lf 270351)) (node (lf 51132458688525) (lf 963870381587365942) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 1004413780731969604) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539279) (lf 7231925398996240449556) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 882806686598234148) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1008892084880637976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040033) (lf 630578720997998600) (lf 2040033) (lf 2040033)) (node (lf 17249018089) (lf 666607517815701512) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301723143) (lf 918823944650850332) (lf 936849888703348774) (lf 5301723143)) (node (lf 1107986125593821334) (lf 810733699665920028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 1004400583371014164) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 1044909887320457224) (lf 8658067553) (lf 8658067553))) (node (node (lf 31337759285257) (lf 102265520717882) (lf 114361558073400) (lf 31337759285257)) (node (lf 15369543813) (lf 1008918473160097838) (lf 15369543813) (lf 15369543813)) (node (lf 16644907238) (lf 1062940778773078054) (lf 16644907238) (lf 16644907238)) (node (lf 3457327) (lf 1098955282677465100) (lf 3457327) (lf 3457327))) (node (node (lf 1826967) (lf 102258473893904) (lf 945870284245319750) (lf 1826967)) (node (lf 1062963875027697860) (lf 8265060181606887161914) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577880275) (lf 1004418178912763974) (lf 16577880275) (lf 16577880275)) (node (lf 3178845) (lf 909808493555843092) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 8560199058696801173524) (lf 155655)) (node (lf 3557072901) (lf 4832215056) (lf 8707908148962381332554) (lf 3557072901)) (node (lf 8781650092016033906830) (lf 123152819290184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 127558315802728) (lf 16980582645) (lf 16980582645))) (node (node (lf 9195012228) (lf 10939662352) (lf 114362363183140) (lf 9195012228)) (node (lf 64325255864371) (lf 1116991671687872536) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817037) (lf 1004413776705437704) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701))) (node (node (lf 5570256915) (lf 10939334702) (lf 1098971775351881770) (lf 5570256915)) (node (lf 32439015923739) (lf 1134992876326420508) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 1099000914557960212) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 8707773004689676255240) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 13087146056) (lf 1044943972181000252) (lf 14698373275)) (node (lf 40136939708425) (lf 963869282075738164) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 122607895019576) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 1098992667683880972) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335443) (lf 3309941) (lf 801731996492808228) (lf 1335443)) (node (lf 3825524745) (lf 100060390408208) (lf 9003056058540317540434) (lf 3825524745)) (node (lf 16309215443) (lf 1008918474234003532) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 1099005860212703327) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 10939334680) (lf 1098989367538040868) (lf 13624270987)) (node (lf 64324987297813) (lf 963882476215304216) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 122604942032908) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 936842190108573704) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182728842672787832836) (lf 138549404860462) (lf 97862709379122) (lf 10182728842672787832836)) (node (lf 1423171021246464028) (lf 9298140883638609985564) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 7047274567) (lf 14966980644) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 666609713080860684) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 1008923975214694486) (lf 1099005860212703292) (lf 85837127537679366701088780)) (node (lf 113813212455051) (lf 963869283820683316) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 13959422012) (lf 7584211023) (lf 7584211023)) (node (lf 3375433) (lf 114359141695508) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 93464662720548) (lf 13221568645)) (node (lf 12550758539) (lf 1008926169741606928) (lf 12550758539) (lf 12550758539)) (node (lf 65426781003847) (lf 9150593986731289870426) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 9002641686692668473352) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537246853) (lf 138551552344088) (lf 6567806593440074252326) (lf 10537246853)) (node (lf 93696104730989123407855654) (lf 138546787516440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248821457) (lf 76972190040076) (lf 17248821457) (lf 17248821457)) (node (lf 2105595) (lf 936849886690082824) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 107214598111286) (lf 114361557811256) (lf 5838659603)) (node (lf 1614019) (lf 100063074762798) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 882796792805621798) (lf 8121032807) (lf 8121032807)) (node (lf 3260709) (lf 6789149493632830849036) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 1117015865977405536) (lf 945863680062013508) (lf 188431)) (node (lf 59928551661581) (lf 1135007169977581622) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 1004418178778546244) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 8560090972305744085012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 98966985670672) (lf 945857082320945188) (lf 11208302727)) (node (lf 32439284424723) (lf 98959536537624) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978131) (lf 1004384089891045384) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056315) (lf 747672307484622856) (lf 2056315) (lf 2056315))) (node (node (lf 113259295359110) (lf 963877533110681628) (lf 909818389160493094) (lf 113259295359110)) (node (lf 66524279136309) (lf 8264952078723155656732) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 7453367386077380771848) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428896601853558792) (lf 981886984287633466) (lf 945857082992246840) (lf 10330428896601853558792)) (node (lf 47834057990151) (lf 1008923970718318638) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 882798991828877354) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 7748515293456293724172) (lf 3227955) (lf 3227955))) (node (node (lf 2214830097) (lf 117653515730960) (lf 8560235114981610897478) (lf 2214830097)) (node (lf 1062963875027648652) (lf 1008918473160097864) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16309182643) (lf 1044957722384859206) (lf 16309182643) (lf 16309182643)) (node (lf 3342685) (lf 1044916484390223892) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 114359142154260) (lf 1106053)) (node (lf 3691372583) (lf 7516569616) (lf 1044950576230367314) (lf 3691372583)) (node (lf 14027440332) (lf 138546787516488) (lf 14027440332) (lf 14027440332)) (node (lf 16980549813) (lf 115455097012306) (lf 16980549813) (lf 16980549813))) (node (node (lf 1122436) (lf 138549404860432) (lf 1098986069003108388) (lf 1122436)) (node (lf 29140480991253) (lf 1116992771199516696) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398229021) (lf 1004418174752014344) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889361469) (lf 936839991085285384) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12013707411) (lf 113260637044782) (lf 882798991627550762) (lf 12013707411)) (node (lf 138001260109995) (lf 8265060165114212745244) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 122606955348004) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 1044949471886901256) (lf 3375377) (lf 3375377))) (node (node (lf 33537051025429) (lf 981896882039767116) (lf 1062960569982206012) (lf 33537051025429)) (node (lf 1477237857281671176) (lf 1116991671688036404) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13429788193594314408036) (lf 1004413779926663224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 1062926485121892364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3408249) (lf 909818389160312868) (lf 872488965)) (node (lf 7046897701) (lf 112155286896656) (lf 7046897701) (lf 7046897701)) (node (lf 1728709) (lf 1135019264605814860) (lf 1728709) (lf 1728709)) (node (lf 16577781943) (lf 630578717038575624) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 113262784528408) (lf 129756331606052) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 1117004865827602456) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 1004403881369075724) (lf 778319) (lf 778319)) (node (lf 140754468897004) (lf 9002776794681489833992) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 10182836931263069331460) (lf 107214463893556) (lf 7453367409167124955186) (lf 10182836931263069331460)) (node (lf 1423205656064065564) (lf 1116978477548830748) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 16040927463) (lf 6376095780) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 8559955859918876213260) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 1117010366271782998) (lf 8707755023276515573828) (lf 88521223348365)) (node (lf 8634004080183119200394) (lf 9150566944242804670516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 127550328660028) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 1062930883167944724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 882786900221427845) (lf 3473791) (lf 882803388063301668) (lf 882786900221427845)) (node (lf 1941675) (lf 136347495825424) (lf 1941675) (lf 1941675)) (node (lf 12618104422856248672278) (lf 1117015860944175200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 6567707497755597504520) (lf 16712130805) (lf 16712130805))) (node (node (lf 918820095354028164) (lf 819744752848519196) (lf 8560054953404329705510) (lf 918820095354028164)) (node (lf 101717107957911) (lf 85766739181596) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 1062972117002059788) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 8707691939896383438856) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 1098979471933276216) (lf 12282159251)) (node (lf 1613893) (lf 1008908577555300398) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 114360350138406) (lf 8121098345) (lf 8121098345)) (node (lf 3424553) (lf 801717703512834060) (lf 3424553) (lf 3424553))) (node (node (lf 1319067) (lf 136352529055856) (lf 1062957271447470148) (lf 1319067)) (node (lf 114912724082829) (lf 1008906379606097974) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986896947) (lf 1044957722250641476) (lf 7986896947) (lf 7986896947)) (node (lf 3424599) (lf 7305739396888977145876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 102265520603152) (lf 1098979471933243428) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 112155286683672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033349713947) (lf 747672311309844488) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266907) (lf 74770817515528) (lf 8255266907) (lf 8255266907))) (node (node (lf 10035172900632860393480) (lf 1008913529384468508) (lf 1098969576328626214) (lf 10035172900632860393480)) (node (lf 3825639449) (lf 819740898920677404) (lf 3825639449) (lf 3825639449)) (node (lf 1892515) (lf 909808494965243924) (lf 1892515) (lf 1892515)) (node (lf 2105569) (lf 8707745983091911983112) (lf 2105569) (lf 2105569))) (node (node (lf 3959660571) (lf 102265521045562) (lf 1098979471933538360) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 1117015860944044078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 93464864456746) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 9002893890470824935436) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 136347495104528) (lf 9003056051943247773766) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 963883575726948424) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867109) (lf 945866978798223434) (lf 68727597867109) (lf 68727597867109)) (node (lf 3440993) (lf 936856484565254164) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 945837291782946836) (lf 1597573)) (node (lf 100066766635142) (lf 98960878764048) (lf 129756331606108) (lf 100066766635142)) (node (lf 1728595) (lf 8265069198701746569292) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1062972121699680338) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885804043) (lf 10939121688) (lf 108857825738788) (lf 2885804043)) (node (lf 33538930286613) (lf 1116994970222805016) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 1044957718224109576) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 8707610875103090622472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 119857706909742) (lf 1062963872678117418) (lf 12013756563)) (node (lf 137451504287914) (lf 7896134290838605381660) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443580645) (lf 14965768228) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 8560235080896750436360) (lf 3490065) (lf 3490065))) (node (node (lf 51129505521685) (lf 1135019269370642508) (lf 134154378182716) (lf 51129505521685)) (node (lf 50032947060747) (lf 8043699249423435006004) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788193594314358860) (lf 1044957721445335096) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3293509) (lf 9003074034455920082956) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1044926379994693668) (lf 1409392645)) (node (lf 1333122668064718884) (lf 7516782608) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 14161584277) (lf 8265123242996786741326) (lf 14161584277) (lf 14161584277)) (node (lf 66528440393833) (lf 7231754255613330292744) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000833945388945089052676) (lf 119859854393368) (lf 1062964968028782628) (lf 81000833945388945089052676)) (node (lf 1098979476296319124) (lf 117655261069336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 7305712368694143107080) (lf 1056863) (lf 1056863))) (node (node (lf 12147990677) (lf 98966986162228) (lf 9002893911361545863218) (lf 12147990677)) (node (lf 1515681) (lf 98960878764078) (lf 1515681) (lf 1515681)) (node (lf 16040911047) (lf 129749620613156) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 882782497342259212) (lf 3522845) (lf 3522845))) (node (node (lf 87971467575436) (lf 119857707090010) (lf 8560199085085080240196) (lf 87971467575436)) (node (lf 51132458688581) (lf 1116991671688364084) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 134155384815676) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 8560036929110215540756) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 119859854393379) (lf 97862709297188) (lf 4764803079)) (node (lf 61026049810471) (lf 810733698323546136) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 7305577260705321746440) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301739535) (lf 85766739091484) (lf 7453286337776762372134) (lf 5301739535)) (node (lf 828762948696850582) (lf 85769423536156) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942187) (lf 747678908379611156) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 909801896486076424) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 1116992774085738550) (lf 8560172056890246201400) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 123151745351726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093924) (lf 91265841201190) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309867) (lf 114358605021196) (lf 3309867) (lf 3309867))) (node (node (lf 1269911) (lf 85763786211344) (lf 9003074065242245660740) (lf 1269911)) (node (lf 130306155323589) (lf 918836583665827898) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 1004413780866187334) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 8707691946493453205524) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 112163272884240) (lf 13959135268) (lf 1122313)) (node (lf 8929061901273753084066) (lf 136347495284760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410684874907) (lf 1004400582565707784) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 114358336389128) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971768328) (lf 1116999920441557020) (lf 9002893904764476096550) (lf 1224996691971768328)) (node (lf 12416639157) (lf 837755297430192156) (lf 12416639157) (lf 12416639157)) (node (lf 1990851) (lf 945837291984273428) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 7748524298456525225992) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 112163272884296) (lf 909834881834975292) (lf 10537361555)) (node (lf 118211393151111) (lf 1135043453861691438) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1004403883919212594) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 7748542315054057996300) (lf 3506487) (lf 3506487))) (node (node (lf 1335331) (lf 85766739034128) (lf 1062963874825601098) (lf 1335331)) (node (lf 114912858300559) (lf 1135020364117164104) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250681396) (lf 1044957722653294666) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3162467) (lf 9002893894868871446548) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3539303) (lf 936859783100186644) (lf 90117)) (node (lf 1368227) (lf 1116978477548142608) (lf 1044946171204436042) (lf 1368227)) (node (lf 8191291231262545068174) (lf 1008926169741606984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 13959422044) (lf 16712114419) (lf 16712114419))) (node (node (lf 4899086345) (lf 119859854393360) (lf 134148203708452) (lf 4899086345)) (node (lf 33538930286643) (lf 981883680853491736) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126021967331868826) (lf 891787499385962504) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 1098953083654012936) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 107214597963822) (lf 9003056034351061729318) (lf 5570207763)) (node (lf 1531963) (lf 1008892084880998428) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 1044957719029415956) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 7748542312855034740744) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 123158389325896) (lf 1062957271447273532) (lf 14698111123)) (node (lf 1035945575395639430) (lf 9150422829054728552500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 1044957721042681906) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 114358605283340) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3178869) (lf 8707908119275567382548) (lf 1204363)) (node (lf 3825524773) (lf 98963563118608) (lf 1044950569250947154) (lf 3825524773)) (node (lf 12470512451469747699730) (lf 8265123241897275113548) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 134155384815708) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 107214597963800) (lf 111056849027108) (lf 11476770955)) (node (lf 33538661720085) (lf 7516782616) (lf 33538661720085) (lf 33538661720085)) (node (lf 105181121531399715726917660) (lf 666609717040283660) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 114852675792886373586534460) (lf 7231889363602151653384) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944596496389) (lf 13087146030) (lf 9002839868166017318962) (lf 15944596496389)) (node (lf 68723570860085) (lf 9298122869240100470812) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611204) (lf 111057050353700) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 8707908112678497615880) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 129749620588604) (lf 51129237020685)) (node (lf 99740291233316286277107722) (lf 8043708256622689763380) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980484301) (lf 122608700391484) (lf 16980484301) (lf 16980484301)) (node (lf 3260743) (lf 882786895388770324) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 909820588183601188) (lf 4630814725)) (node (lf 58827831894059) (lf 981902372551442448) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443285653) (lf 9298167937122211463254) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515496) (lf 630578720796672008) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537246859) (lf 13087146008) (lf 1062977062656868388) (lf 10537246859)) (node (lf 31339772796967) (lf 1117015860944044056) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 122609506287628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 7231952413996934955016) (lf 909407) (lf 909407))) (node (node (lf 3691192343) (lf 1135014320561684532) (lf 1044932977064902706) (lf 3691192343)) (node (lf 581699) (lf 837769590141796398) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 801731999512805414) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 1044912086343516172) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 123156241973344) (lf 1044949475913433156) (lf 778273)) (node (lf 59928551710733) (lf 1008906378532159542) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 114362363404356) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162451) (lf 7305712375291212873748) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79187223900077411688054791) (lf 107212852920336) (lf 891813885987192868) (lf 79187223900077411688054791)) (node (lf 1466419) (lf 85769423388696) (lf 1466419) (lf 1466419)) (node (lf 16644833494) (lf 1004379691844468744) (lf 16644833494) (lf 16644833494)) (node (lf 141303956185273) (lf 8559955857719852957704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 8560118003799113007142) (lf 5301985295)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 1004403881905946644) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1062924286098374664) (lf 8658034801) (lf 8658034801))) (node (node (lf 84626873552489231146975240) (lf 918841538850160698) (lf 1044949475108126776) (lf 84626873552489231146975240)) (node (lf 1026932878448541828) (lf 112157702848558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16644907236) (lf 1062972118746890278) (lf 16644907236) (lf 16644907236)) (node (lf 3506479) (lf 7305793435686459179020) (lf 3506479) (lf 3506479))) (node (node (lf 999887088542466190) (lf 4832034832) (lf 114362497597510) (lf 999887088542466190)) (node (lf 936861435992506508) (lf 1116994970223247418) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880243) (lf 108858027245638) (lf 16577880243) (lf 16577880243)) (node (lf 3244381) (lf 114359141892116) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 8707773011286746021908) (lf 155659)) (node (lf 6778429477) (lf 112155286683664) (lf 9003056054142271029322) (lf 6778429477)) (node (lf 123709085573325) (lf 1117015860944044104) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712114405) (lf 129756331606111) (lf 16712114405) (lf 16712114405))) (node (node (lf 9195012228) (lf 13087146000) (lf 107758314094628) (lf 9195012228)) (node (lf 33538661834789) (lf 1135006070465789976) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 114358336872456) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 747672308961034248) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570453523) (lf 13086818350) (lf 7305793452179133595690) (lf 5570453523)) (node (lf 67623924949035) (lf 7600977378459460927516) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 91265840758820) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 9002920909869565952008) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 136352529055816) (lf 114362765885500) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 981883680853655604) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722662989) (lf 882806688410271800) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309885) (lf 945832893736435724) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1597587) (lf 3342709) (lf 828753594659684388) (lf 1597587)) (node (lf 7046897703) (lf 100063074762768) (lf 1062977062656868444) (lf 7046897703)) (node (lf 16309248211) (lf 9150593979034708475980) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 1099005867393450088) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 13086818328) (lf 115462680231972) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 981896874993221656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 1004393985764278284) (lf 794719) (lf 794719)) (node (lf 140754468946164) (lf 765686709618032648) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10182836931263069331474) (lf 138551552344110) (lf 1044932977064640562) (lf 10182836931263069331474)) (node (lf 1423205656064114740) (lf 1008892085954936860) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7047274535) (lf 115455096930340) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 6789068428839538032652) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 7453376426261984362564) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 9150548929844295155764) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 14966980668) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 945837291111481364) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 1044928579017981988) (lf 10000375941)) (node (lf 15772115115) (lf 1135026961187029008) (lf 15772115115) (lf 15772115115)) (node (lf 47834326425623) (lf 9298167939321234718810) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 666607514057605128) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 112710479093893) (lf 89620667023388) (lf 765703200144965670) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 1135043453861691416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206689) (lf 1044912086343999500) (lf 15101206689) (lf 15101206689)) (node (lf 2105591) (lf 7748461248061741924360) (lf 2105591) (lf 2105591))) (node (node (lf 3691175943) (lf 918834390481076278) (lf 101161244262456) (lf 3691175943)) (node (lf 1630403) (lf 1116992771199516718) (lf 1630403) (lf 1630403)) (node (lf 7047274569) (lf 1004410480183771174) (lf 7047274569) (lf 7047274569)) (node (lf 3309861) (lf 747674507984289804) (lf 3309861) (lf 3309861))) (node (node (lf 778263) (lf 1135030262339436640) (lf 8560235113882099269700) (lf 778263)) (node (lf 59929625468941) (lf 8265060179407863906358) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 107758515617860) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 9002812830075578630164) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 107214463729680) (lf 101161244229668) (lf 13355786375)) (node (lf 63225878470707) (lf 100059182383128) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978123) (lf 74771018842120) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 765686706262540296) (lf 8389615731) (lf 8389615731))) (node (node (lf 9346855575561) (lf 981870486713819164) (lf 91265639612454) (lf 9346855575561)) (node (lf 3825655833) (lf 810733702350274588) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 936856483759947784) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428900450345598984) (lf 981891933633462330) (lf 8560235107285029503032) (lf 10330428900450345598984)) (node (lf 56630687883271) (lf 1008926169741606958) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960523) (lf 1004410480452206634) (lf 7449960523) (lf 7449960523)) (node (lf 3277107) (lf 882782498953134092) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 119852807421968) (lf 1044943972181180486) (lf 6509830173)) (node (lf 1695823) (lf 112157702848584) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1062958370959122502) (lf 2007157) (lf 2007157)) (node (lf 3318163) (lf 1098959680723976212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1044949472692207636) (lf 1138821)) (node (lf 3154436103) (lf 136347495284752) (lf 1062964974739882066) (lf 3154436103)) (node (lf 123159329751244) (lf 1135043453861691464) (lf 123159329751244) (lf 123159329751244)) (node (lf 9298276040563618513076) (lf 1044950569250971730) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1138699) (lf 138551552344080) (lf 909835981346619428) (lf 1138699)) (node (lf 64324987412517) (lf 1135007169977434136) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 74772965220360) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 7748380183268449107976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 113262784528430) (lf 8560172049193664806954) (lf 14161191059)) (node (lf 138001260109979) (lf 918820093407363100) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 122607492284452) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 1062963870396416008) (lf 3408145) (lf 3408145))) (node (node (lf 51129237069845) (lf 1008918477656555596) (lf 13959397436) (lf 51129237069845)) (node (lf 1663051) (lf 1135006070465953844) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 122609506648120) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178821) (lf 1098955282677727244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 114360349671460) (lf 1409359877)) (node (lf 7046733833) (lf 113254932742160) (lf 7046733833) (lf 7046733833)) (node (lf 2007251) (lf 8265105228598277226574) (lf 2007251) (lf 2007251)) (node (lf 16577650871) (lf 6124949611188743929864) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 117658683621400) (lf 134154378182692) (lf 1155085)) (node (lf 134702591025301) (lf 1135019264605519896) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843423) (lf 76972189777932) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 6789203534629336137736) (lf 1056891) (lf 1056891))) (node (node (lf 10537312403) (lf 963869287243235380) (lf 936856486578520114) (lf 10537312403)) (node (lf 516155) (lf 1134992876326748188) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 14966030372) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 747674506507878412) (lf 3391773) (lf 3391773))) (node (node (lf 720662262378037388) (lf 1117010368419266646) (lf 9002902928456405270596) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 1008905280094470196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 127558314950716) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 1098959680723779604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 3506559) (lf 891810587452260388) (lf 1105927)) (node (lf 15906201741) (lf 138546787516432) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248573974) (lf 1135030259722092640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 6789068426640514777096) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 878301993364799516) (lf 9002776811174164250662) (lf 1171471)) (node (lf 135802102669491) (lf 918820090991198236) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 1099000914021089292) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 9002839845076273135624) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 7305793459875714990136) (lf 14429642899)) (node (lf 11953940561512800755778) (lf 112155286896686) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584161865) (lf 122609506500646) (lf 7584161865) (lf 7584161865)) (node (lf 3457321) (lf 936849886958518284) (lf 3457321) (lf 3457321))) (node (node (lf 1319063) (lf 138549404860528) (lf 1098986069003305028) (lf 1319063)) (node (lf 130305886871749) (lf 1116992771199991862) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332435) (lf 1062957271447494724) (lf 8255332435) (lf 8255332435)) (node (lf 3473751) (lf 936849887495389204) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355901063) (lf 10939334672) (lf 107756703416356) (lf 13355901063)) (node (lf 102816619602099) (lf 119852807602200) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072629275) (lf 1004393985495842824) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255135803) (lf 882780298319003656) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224988445433233416) (lf 89620667564060) (lf 936856485773213734) (lf 1224988445433233416)) (node (lf 8120639541) (lf 7527091322972686172188) (lf 8120639541) (lf 8120639541)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9002893888271801679880) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 9003056044246666379320) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 1135030259721961518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261412394) (lf 1044957720505810986) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408183) (lf 891789698207891468) (lf 3408183) (lf 3408183))) (node (node (lf 1319069) (lf 138546786795536) (lf 945870284513755210) (lf 1319069)) (node (lf 12322920488879339913230) (lf 981897974504865864) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 1004418179181199434) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473761) (lf 882786896999645204) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 8560235087493820203028) (lf 1138823)) (node (lf 126456052375714) (lf 918833285130780688) (lf 134154378182748) (lf 126456052375714)) (node (lf 63228026216531) (lf 8043744298613848326220) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 1099000918718709842) (lf 7986896951) (lf 7986896951))) (node (node (lf 5033385995) (lf 13086605336) (lf 1044943972181000228) (lf 5033385995)) (node (lf 64325524332597) (lf 112155286896664) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718491165) (lf 1062924286098661384) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419804) (lf 9002758780282980319240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 119859854393390) (lf 9003056036550084984874) (lf 14161240211)) (node (lf 137451504287898) (lf 8043708243428550230044) (lf 137451504287898) (lf 137451504287898)) (node (lf 15638241477) (lf 107758515421220) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 8707809033486695284744) (lf 3522833) (lf 3522833))) (node (node (lf 33537319477261) (lf 963883583041880142) (lf 115454895603772) (lf 33537319477261)) (node (lf 58829979639883) (lf 8265060178308352278580) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1062972119954849848) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 765693303332306964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 1062940778772611108) (lf 2483134469)) (node (lf 1333122668064718856) (lf 136347495497744) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16443400341) (lf 9298140911126400680014) (lf 16443400341) (lf 16443400341)) (node (lf 66528440393785) (lf 7305541231908302716936) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887797105876965343236) (lf 123156241842200) (lf 1098993765584617508) (lf 9887797105876965343236)) (node (lf 1098979476296319124) (lf 1135024762163740696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 891789698409218060) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 801715506637062152) (lf 1007735) (lf 1007735))) (node (node (lf 12147925125) (lf 107214464221236) (lf 8560181060790966075442) (lf 12147925125)) (node (lf 2105529) (lf 1008905279020367918) (lf 2105529) (lf 2105529)) (node (lf 16040911015) (lf 129757338239012) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 909804095509135372) (lf 3359007) (lf 3359007))) (node (node (lf 86321998758028) (lf 119859854573658) (lf 8707773037675025088580) (lf 86321998758028)) (node (lf 59928551710789) (lf 1135006070466281524) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 891820484734795844) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359055) (lf 8560054943508725055508) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 123156241842243) (lf 1044932977064558628) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 85766739034136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1843415) (lf 122606687084582) (lf 1843415) (lf 1843415)) (node (lf 16712114409) (lf 7453151213295266594824) (lf 16712114409) (lf 16712114409))) (node (node (lf 3154239499) (lf 89620667236380) (lf 8560090982201348735014) (lf 3154239499)) (node (lf 1107986675685277862) (lf 1116978477548290076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 876579) (lf 1004393986301149204) (lf 876579) (lf 876579)) (node (lf 1153058960071049438) (lf 114358336585736) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 963870385950048390) (lf 1116999922186387510) (lf 8560181064089500958776) (lf 963870385950048390)) (node (lf 11953940561512599404548) (lf 7516782638) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355080093924) (lf 122606687322150) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326251) (lf 76971988451340) (lf 3326251) (lf 3326251))) (node (node (lf 1269903) (lf 3087204368) (lf 909835982554611782) (lf 1269903)) (node (lf 114912724033677) (lf 981886979388538938) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 114362497622086) (lf 16846332147) (lf 16846332147)) (node (lf 3440987) (lf 9002839851673342902292) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13745036271623) (lf 113262784528400) (lf 115454224334884) (lf 13745036271623)) (node (lf 8929043885775664726162) (lf 138546786975768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855771) (lf 1004403881100640264) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 945830694041714696) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1044949473900167206) (lf 1204243)) (node (lf 136901614297269) (lf 918820090991411228) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 891787499184635912) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 113262784528456) (lf 114362363183164) (lf 10537361547)) (node (lf 127007486173319) (lf 819754093060210740) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726059) (lf 122607492366386) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 909804096717406220) (lf 3522871) (lf 3522871))) (node (node (lf 303139) (lf 918820090991050768) (lf 1098992671844630602) (lf 303139)) (node (lf 131405666967751) (lf 981902372551442504) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724918087124272316468) (lf 1062960569982378058) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3228003) (lf 7453376399873705295892) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 7748542319452104507412) (lf 155653)) (node (lf 1400995) (lf 1134992876326060048) (lf 1062960569982353482) (lf 1400995)) (node (lf 8781650092566125297806) (lf 119854284357704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 14966980700) (lf 16980549875) (lf 16980549875))) (node (node (lf 4899151881) (lf 123156241842192) (lf 891820483057057828) (lf 4899151881)) (node (lf 31339638579237) (lf 1008905279020367896) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331803290) (lf 1004411577682149384) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 6272640657369000624136) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570224147) (lf 102265520603182) (lf 882798990016872490) (lf 5570224147)) (node (lf 33539064487979) (lf 85769423749148) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 1062930883168428052) (lf 7852597349) (lf 7852597349)) (node (lf 3408135) (lf 909801897694150664) (lf 3408135) (lf 3408135))) (node (node (lf 12550627467) (lf 7516782627) (lf 1098986069003108412) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 918833285130944564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 1044949472155336716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3228021) (lf 9003056024455457079316) (lf 1335435)) (node (lf 2617548809) (lf 1116991671687872528) (lf 1098993765584699474) (lf 2617548809)) (node (lf 12470512453668770955282) (lf 981896876469731404) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 1062977062656868447) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 102265520603160) (lf 1044946171204288548) (lf 13624254603)) (node (lf 64325524299813) (lf 136347495497752) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492372788972978204) (lf 1004384090159480844) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105067245805) (lf 7305676339897124077576) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 136350381572142) (lf 882803388063383602) (lf 29139004497941)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 122609103093796) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 9003056017858387312648) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 981902377450422358) (lf 134148203970620) (lf 51131384569877)) (node (lf 99740291233317385788735498) (lf 9150512901047276126260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135037413930598604) (lf 122608834625596) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293511) (lf 891794094777729044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 114360618139684) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 117655261069328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134154513055892) (lf 1117010363386036310) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445950943288) (lf 8559919828922833928200) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 112710479093899) (lf 136350381572120) (lf 1099005860212703268) (lf 112710479093899)) (node (lf 65424633258007) (lf 1135030259721961496) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976450695200) (lf 945832893937762316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909375) (lf 7305739390291907379208) (lf 909375) (lf 909375))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 1098976173398655026) (lf 5838675991)) (node (lf 614467) (lf 963870381587218478) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1004400584578973734) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1062926485121433612) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 123158389456992) (lf 1062963874422947908) (lf 221207)) (node (lf 59929625468997) (lf 100063074910262) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 122609506746436) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195219) (lf 936846588960456724) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597689991) (lf 10939121680) (lf 909828284765110308) (lf 9597689991)) (node (lf 32439284441139) (lf 1116978477548142616) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 666607515869544456) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 8707529810309797806088) (lf 16712016057) (lf 16712016057))) (node (node (lf 13892706443) (lf 927848736091652124) (lf 9002839861568947552294) (lf 13892706443)) (node (lf 3825655861) (lf 7896017197248293535772) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 81368088805396) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 1098953083654209544) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330320810210796666888) (lf 963872585778118714) (lf 1062963873617641528) (lf 10330320810210796666888)) (node (lf 1630279) (lf 1117004865827602478) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1099000915765919782) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 7453367388276404027404) (lf 3522863) (lf 3522863))) (node (node (lf 1318945) (lf 112155286503440) (lf 1044949476047650886) (lf 1318945)) (node (lf 1062963875027697804) (lf 963882476215304264) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16846315731) (lf 122608834805830) (lf 16846315731) (lf 16846315731)) (node (lf 3277149) (lf 945837291111677972) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3260781) (lf 9002920916466635718676) (lf 286739)) (node (lf 10773348927598900822020) (lf 119852807602192) (lf 9003074068540780544074) (lf 10773348927598900822020)) (node (lf 123159329751244) (lf 1135030259721961544) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712114357) (lf 129757339058284) (lf 16712114357) (lf 16712114357))) (node (node (lf 9195012228) (lf 136350381572112) (lf 1044942872669356068) (lf 9195012228)) (node (lf 33538661834773) (lf 100060390408216) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 122609506254856) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558077) (lf 7231871349203642138632) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10134659219) (lf 112161125400622) (lf 7453367404769078444074) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 7896125283639350624284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 122606686879780) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 945870280084570120) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 138549404860488) (lf 111056849027132) (lf 1286173)) (node (lf 57729259970569) (lf 1008905279020531764) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1004410481391730744) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326269) (lf 8560235083095773691916) (lf 3326269) (lf 3326269)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 91263491948580) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 1135007169977434128) (lf 1099005860212703324) (lf 7046750217)) (node (lf 14698569875) (lf 9298167931624653324364) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 112161125400600) (lf 13959397412) (lf 13624369291)) (node (lf 101716973740181) (lf 1008918473160097816) (lf 101716973740181) (lf 101716973740181)) (node (lf 778331) (lf 765688908842614796) (lf 778331) (lf 778331)) (node (lf 140754468946156) (lf 8560054936911655288840) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10182836929063844724740) (lf 819754099167117364) (lf 1098976173398392882) (lf 10182836929063844724740)) (node (lf 1423205656064114716) (lf 9150593952646429409308) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6912794663) (lf 122609640030244) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 117658683834454) (lf 936857587298123844) (lf 85837127663781805736280076)) (node (lf 8634058124478226456770) (lf 9298122882434240004148) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960527) (lf 122609640030268) (lf 7449960527) (lf 7449960527)) (node (lf 3539273) (lf 81370034765844) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 828760191729549348) (lf 13221601413)) (node (lf 1053944578863022218) (lf 1117015860944044048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672326) (lf 1117012562409291866) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710125199416) (lf 6124985639985762959368) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13758472325) (lf 107212853067804) (lf 7231889380094826070054) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 810733698323693596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1153045214564843680) (lf 1044957718492545036) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105583) (lf 828737104401334280) (lf 2105583) (lf 2105583))) (node (node (lf 5838659591) (lf 981884785264377910) (lf 1044936275599523896) (lf 5838659591)) (node (lf 1663171) (lf 1135007169977434158) (lf 1663171) (lf 1663171)) (node (lf 8121032805) (lf 1004411579695415334) (lf 8121032805) (lf 8121032805)) (node (lf 3326245) (lf 8560036924712169029644) (lf 3326245) (lf 3326245))) (node (node (lf 778255) (lf 1135030264486920288) (lf 9002956971651933814852) (lf 778255)) (node (lf 114912724082885) (lf 8043708257722201391158) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679219) (lf 122608700588100) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 828743699323617300) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 1044936275599491108) (lf 11208351879)) (node (lf 92487031319406406334308386) (lf 102258474074136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398212635) (lf 74773166325768) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 801715503818375176) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 981891931620196380) (lf 1044926379994873894) (lf 18143082815497)) (node (lf 8120639543) (lf 9150395794262824747036) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 891794096455729172) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 882780299929878536) (lf 2105597) (lf 2105597))) (node (node (lf 10330428900450345582600) (lf 1008908582051905594) (lf 1044936275599786040) (lf 10330428900450345582600)) (node (lf 98531217821735768226848834) (lf 1117012562409111598) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960491) (lf 114360618573866) (lf 7449960491) (lf 7449960491)) (node (lf 3326259) (lf 8560172032700990390284) (lf 3326259) (lf 3326259))) (node (node (lf 2214797329) (lf 123151744958480) (lf 1098987168514932806) (lf 2214797329)) (node (lf 61028197556295) (lf 1117004865827602504) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 1099000917913403462) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375457) (lf 7305793440084505690132) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1062963871201722388) (lf 1204357)) (node (lf 56628003266567) (lf 138546786975760) (lf 1098993771758911570) (lf 56628003266567)) (node (lf 15034097870) (lf 7896134317226884448332) (lf 15034097870) (lf 15034097870)) (node (lf 8121147495) (lf 1044957723190165586) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885787659) (lf 89620666875928) (lf 114362497417252) (lf 2885787659)) (node (lf 64324987412501) (lf 102259413696536) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057741) (lf 74773166784520) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 747672311108517896) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 117658683621422) (lf 9002893906963499352106) (lf 12013723795)) (node (lf 138001260044443) (lf 9150503880653881835548) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 122607894986788) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 1098992667415445512) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025421) (lf 112163273179212) (lf 127557308317756) (lf 33537051025421)) (node (lf 50033081294923) (lf 7600977391653600460852) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 1004418177973239864) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227973) (lf 8707908114877520871436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 945847186716147748) (lf 2483101701)) (node (lf 7046897673) (lf 117653516124176) (lf 7046897673) (lf 7046897673)) (node (lf 1728661) (lf 963883577471844430) (lf 1728661) (lf 1728661)) (node (lf 9150697582724241866934) (lf 6789032397843495747592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944059559941) (lf 117660831105048) (lf 115454895603748) (lf 15944059559941)) (node (lf 101167217918100) (lf 981897974504865816) (lf 101167217918100) (lf 101167217918100)) (node (lf 1827035) (lf 122604942229516) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 801715504489578504) (lf 1056887) (lf 1056887))) (node (node (lf 12147925139) (lf 981883685752750132) (lf 882803389674061874) (lf 12147925139)) (node (lf 516151) (lf 9298275991627431346204) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 127550328922148) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 828739301008506892) (lf 3440925) (lf 3440925))) (node (node (lf 720662262378037388) (lf 1135024766928781398) (lf 936859786321412164) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 9150593965840568942644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 129749620613180) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 6789149498030877360148) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 114361155076132) (lf 1006706695)) (node (lf 1941645) (lf 1135043453861691408) (lf 1941645) (lf 1941645)) (node (lf 14430134471) (lf 9298276029010826690656) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 666607515668217864) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140973575) (lf 837759151358033948) (lf 801731997163995174) (lf 1140973575)) (node (lf 101717107859607) (lf 927827290380156956) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 81370236092436) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 882780298319200264) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 100066497790006) (lf 936856486981173304) (lf 12282159239)) (node (lf 11953832472922519257092) (lf 113254932742190) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032777) (lf 945847187588923430) (lf 8121032777) (lf 8121032777)) (node (lf 3162411) (lf 8560117989505461846028) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 138551552344176) (lf 8707908145663846449220) (lf 1319055)) (node (lf 112713566560397) (lf 1135007169977909302) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255332403) (lf 1062972120760156228) (lf 8255332403) (lf 8255332403)) (node (lf 3490135) (lf 828743701471100948) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 13086818320) (lf 108856349261860) (lf 13356032135)) (node (lf 133603213615283) (lf 123151745138712) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 1004396184519131144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 891787497707962376) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784716) (lf 107212853608476) (lf 8560172046994641551398) (lf 1224996691971784716)) (node (lf 66524279119897) (lf 819740901605031964) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925315) (lf 114359142178836) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7453376393276635529224) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 1116999922454822970) (lf 9003074058645175894072) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 136347495825454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1062942977796333610) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 8560181039900245147660) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 85764994203664) (lf 114362766032970) (lf 15100813469)) (node (lf 114912858300615) (lf 1008919572671742024) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250681444) (lf 111057050501194) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3490145) (lf 8560172037099036901396) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8707809040083765051412) (lf 1204359)) (node (lf 126455045701766) (lf 927840484519739408) (lf 1062977069367787624) (lf 126455045701766)) (node (lf 50033618214931) (lf 8265105227498765598796) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 127550328922204) (lf 7986798679) (lf 7986798679))) (node (node (lf 5033517067) (lf 98966985670680) (lf 1098987168514752548) (lf 5033517067)) (node (lf 31339638464533) (lf 113254932742168) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839492374438441861196) (lf 1062972116733624328) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658419772) (lf 6567806576947399835656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161436819) (lf 123156241842222) (lf 828760191998033970) (lf 14161436819)) (node (lf 137451504222362) (lf 927827292662120476) (lf 137451504222362) (lf 137451504222362)) (node (lf 16443613413) (lf 122608700391460) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 1044909887320719368) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521677) (lf 981897981551394894) (lf 1044950569250865212) (lf 51129505521677)) (node (lf 99740291233317385855918146) (lf 918833287546896436) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726093) (lf 1098979471933562936) (lf 15906726093) (lf 15906726093)) (node (lf 3162439) (lf 801722100888141844) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1098969576328445988) (lf 4630618117)) (node (lf 1333122668064702472) (lf 138546787188752) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 2007237) (lf 8265123247394833252438) (lf 2007237) (lf 2007237)) (node (lf 70926621122665) (lf 7453115184498247565320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9887797112474236461066) (lf 123158389325848) (lf 127550328897572) (lf 9887797112474236461066)) (node (lf 134152566751380) (lf 1008926169741606936) (lf 134152566751380) (lf 134152566751380)) (node (lf 70925010313249) (lf 1004411577950584844) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007727) (lf 8560090965708674318344) (lf 1007727) (lf 1007727))) (node (node (lf 810733704834072708) (lf 1116991671687872547) (lf 9002902918560800620594) (lf 810733704834072708)) (node (lf 17181376672) (lf 98963563118638) (lf 17181376672) (lf 17181376672)) (node (lf 16577781959) (lf 134148203995172) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 114358604824588) (lf 3440927) (lf 3440927))) (node (node (lf 87971467526284) (lf 1117012565295038554) (lf 9002920942854914785348) (lf 87971467526284)) (node (lf 42336231399437) (lf 9298276004821570879540) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 1004411581708681284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440975) (lf 6789203541226405904404) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764852231) (lf 10938941456) (lf 1098976173398310948) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 918820090991050776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040023) (lf 122609103093823) (lf 2040023) (lf 2040023)) (node (lf 136905641238713) (lf 936830095480487944) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301723147) (lf 85766739353628) (lf 9002812839971183280166) (lf 5301723147)) (node (lf 1107986675685277846) (lf 1134992876326207516) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 942115) (lf 1004396185324437524) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 945830694041911304) (lf 8658067577) (lf 8658067577))) (node (node (lf 13745439023113) (lf 1135007172595253302) (lf 936859785516105784) (lf 13745439023113)) (node (lf 15369609413) (lf 136347495497774) (lf 15369609413) (lf 15369609413)) (node (lf 15638249700) (lf 1044926379995160614) (lf 15638249700) (lf 15638249700)) (node (lf 3359023) (lf 1044912086343712780) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 98959536357392) (lf 8560199086184591867974) (lf 1826971)) (node (lf 130306155323533) (lf 102262098165818) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 122609506762822) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 882786895388966932) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209159) (lf 117658683621392) (lf 6174507044) (lf 40133852209159)) (node (lf 8929061900174174208146) (lf 819754091852234776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 122604673794056) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 74772964999176) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 98966985670702) (lf 1044926379995136038) (lf 1543675923)) (node (lf 16711622839) (lf 927827290380369948) (lf 16711622839) (lf 16711622839)) (node (lf 1597603) (lf 81370236551188) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 8560181037701221892104) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 117660831105096) (lf 945863679390810172) (lf 12550643867)) (node (lf 1035945575865442498) (lf 8264961099116549947444) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 1004410480989077554) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 8560199054298754662412) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 981870486713761808) (lf 945866978596896842) (lf 319523)) (node (lf 114912858267791) (lf 1008923970718318664) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936101522781798452) (lf 1099000918181838922) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3260771) (lf 891794096254402580) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90119) (lf 3506539) (lf 909808494763917332) (lf 90119)) (node (lf 1466531) (lf 98959536537616) (lf 1098989367538188362) (lf 1466531)) (node (lf 8781650092566125265038) (lf 1135026961187029064) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662517) (lf 127557308317791) (lf 16443662517) (lf 16443662517))) (node (node (lf 9195012228) (lf 123158389325840) (lf 909834881834975268) (lf 9195012228)) (node (lf 31339638579221) (lf 98963563118616) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 909801897895477256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 6567788562548890320904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422773267) (lf 107214866432046) (lf 1044928579018129450) (lf 3422773267)) (node (lf 33539064422427) (lf 1116978477548503068) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 1062972117538930708) (lf 7047258181) (lf 7047258181)) (node (lf 3457287) (lf 8560199052099731406856) (lf 3457287) (lf 3457287))) (node (node (lf 14698111115) (lf 7516782659) (lf 114362497417276) (lf 14698111115)) (node (lf 57729259987013) (lf 927840484519903284) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 101161445589048) (lf 1941613) (lf 1941613)) (node (lf 3178813) (lf 1062963870664851468) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597579) (lf 3277173) (lf 765703198936973348) (lf 1597579)) (node (lf 7046750245) (lf 1135006070465789968) (lf 8707908153360427843666) (lf 7046750245)) (node (lf 14698602707) (lf 9298140910026889052236) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1062977070374420584) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 107214866432024) (lf 1062960569982205988) (lf 11476787339)) (node (lf 64325524299797) (lf 138546787188760) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839492374438441746460) (lf 76972189581324) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 141304224719085) (lf 7453250292487068925960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29138736029701) (lf 136352529055790) (lf 114361155158066) (lf 29138736029701)) (node (lf 68723570810909) (lf 981870488190664732) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986815079) (lf 13959421988) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 9003074032256896827400) (lf 3375385) (lf 3375385))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 1062977062656868412) (lf 51131384569869)) (node (lf 120410416455883) (lf 8265105214304626065460) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 111057050353724) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 909808493555646484) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 945849385739436068) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 1135024762163740688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 1008926170815397978) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 8707493781512778776584) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13758472331) (lf 136352529055768) (lf 1099008059235991588) (lf 13758472331)) (node (lf 93694038668630720082395158) (lf 136347495825432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585337444088922144) (lf 1004418175020449804) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 7453313342881852227592) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 878304194132918326) (lf 9003056040948131495986) (lf 3691175955)) (node (lf 680003) (lf 1008906378532012078) (lf 680003) (lf 680003)) (node (lf 7584161895) (lf 1004403883113906214) (lf 7584161895) (lf 7584161895)) (node (lf 3227941) (lf 1098955282677268492) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 1117015863829921888) (lf 1098992671441977412) (lf 221199)) (node (lf 51132458639373) (lf 1116992771199664182) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 945863680263340100) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227987) (lf 801722103706828820) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10134560903) (lf 13086605328) (lf 114361557778468) (lf 10134560903)) (node (lf 63225878454323) (lf 1134992876326060056) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398278219) (lf 666607518017028104) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 9002677715489687502856) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892706439) (lf 963859940924637212) (lf 882796790993616934) (lf 13892706439)) (node (lf 31339772813337) (lf 8043591149838238384156) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 122605479100436) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 7305793433487435923464) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345598996) (lf 963877535123947578) (lf 1098992670636671032) (lf 10330428900450345598996)) (node (lf 47834058006599) (lf 1117005965339246638) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 93464864194602) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 936856484028383244) (lf 3162419) (lf 3162419))) (node (node (lf 2214830105) (lf 113254932348944) (lf 1098992671576195142) (lf 2214830105)) (node (lf 1062962225558880396) (lf 981896874993221704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315699) (lf 1044943972181205062) (lf 16846315699) (lf 16846315699)) (node (lf 3293533) (lf 81370034962452) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 945870280889876500) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 123151745138704) (lf 115462680313938) (lf 1368103)) (node (lf 123159329751244) (lf 136347495825480) (lf 123159329751244) (lf 123159329751244)) (node (lf 16980549861) (lf 134155385569396) (lf 16980549861) (lf 16980549861))) (node (node (lf 1122438) (lf 136352529055760) (lf 1062957271447273508) (lf 1122438)) (node (lf 64325524299827) (lf 100063074762776) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605901) (lf 945830694914506760) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889492573) (lf 7305658325498614562824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403094675) (lf 112163272884270) (lf 936856486041649194) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 8043699236229295472668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 93464864047140) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 114358336847880) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 138551552344136) (lf 1044946171204288572) (lf 15944730714125)) (node (lf 1477237857281687560) (lf 98963563282484) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 110016824881924623630630988) (lf 1004411580903374904) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 1044912086343974924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3375481) (lf 882796790993436708) (lf 1089541)) (node (lf 3825508361) (lf 102259413696528) (lf 9003074085033454960744) (lf 3825508361)) (node (lf 8929206034056095482002) (lf 1117004865827897420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 112163272884248) (lf 127557308317732) (lf 13624500363)) (node (lf 134702591025331) (lf 112157702848536) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 828739303625916428) (lf 778327) (lf 778327)) (node (lf 139105000128748) (lf 8707628889501600137224) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10182836931262867980292) (lf 837768497676632116) (lf 7305793456577180106802) (lf 10182836931262867980292)) (node (lf 11658900734477227950108) (lf 9298167905236374257692) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 108203214782563847118569510) (lf 6174531620) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244315) (lf 936830095748923404) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 117660831318102) (lf 891820484533469252) (lf 86322065875085)) (node (lf 8043708269824413548682) (lf 8265123228703135580212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 6376095804) (lf 7449927727) (lf 7449927727)) (node (lf 3162443) (lf 1044916484390027284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 97860561813540) (lf 13221666949)) (node (lf 1400973) (lf 1135030259721961488) (lf 1400973) (lf 1400973)) (node (lf 12617996332616565440534) (lf 1135026961187209306) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554793) (lf 6272559592575707807752) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13758603405) (lf 810737553593761820) (lf 936842192121839654) (lf 13758603405)) (node (lf 101717107957927) (lf 819740897712652316) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 1062926485121916940) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 8560117987306438590472) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 1062950674377441336) (lf 5838921751)) (node (lf 1728707) (lf 102259413696558) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 1004413778718703654) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375401) (lf 9002758782482003574796) (lf 3375401) (lf 3375401))) (node (node (lf 86441664369572614215221262) (lf 136350381572208) (lf 1044942872669552708) (lf 86441664369572614215221262)) (node (lf 130306155323595) (lf 963870383332311094) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986896979) (lf 1044942872669577284) (lf 7986896979) (lf 7986896979)) (node (lf 3359063) (lf 7231952420594004721684) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 107214597963792) (lf 1062950674377408548) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 4832215064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626072694859) (lf 122604673597448) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 828737101985251336) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 1008895937198424092) (lf 1062940778772791334) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 9297969746852769595420) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 8560172030501967134728) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1062950674377703480) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 123152819290158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255266891) (lf 1004418177033715754) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 8707745985290935238668) (lf 3424565) (lf 3424565))) (node (node (lf 6509830169) (lf 7516389392) (lf 8707908146763358076998) (lf 6509830169)) (node (lf 43435743043599) (lf 1135019264605519944) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329415221) (lf 122609506795594) (lf 68727329415221) (lf 68727329415221)) (node (lf 3408225) (lf 7453367392674450538516) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1098992668220751892) (lf 1335429)) (node (lf 127005875298439) (lf 819754091852234768) (lf 127557308317788) (lf 127005875298439)) (node (lf 15034097868) (lf 8043708269816829296716) (lf 15034097868) (lf 15034097868)) (node (lf 8121147479) (lf 1062964968028889170) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 107212852920344) (lf 945864778902454308) (lf 5033271307)) (node (lf 33538930286629) (lf 102262098051096) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555702301) (lf 1044909887320743944) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 8560036922513145774088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 117660831105070) (lf 8560181056392919564330) (lf 14161207443)) (node (lf 102816283967642) (lf 9298077833243826683932) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906709733) (lf 6375833636) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 945830694713180168) (lf 3457297) (lf 3457297))) (node (node (lf 18143888187405) (lf 1117004870861127756) (lf 129756331606076) (lf 18143888187405)) (node (lf 58829979623499) (lf 7896125296833490157620) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788191944845590604) (lf 1044936275599810616) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3260741) (lf 9003056020057410568204) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 91265639432228) (lf 4630585349)) (node (lf 1333096278577676296) (lf 123151745351696) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 16443400389) (lf 9298122896727891165262) (lf 16443400389) (lf 16443400389)) (node (lf 2039929) (lf 630578718649188360) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 119857706909720) (lf 1044950569250865188) (lf 42333143965709)) (node (lf 134152768102578) (lf 1135020364117164056) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 7231925392399170682888) (lf 1056879) (lf 1056879))) (node (node (lf 10537312389) (lf 1008905283517022260) (lf 8560172053591711318066) (lf 10537312389)) (node (lf 516143) (lf 819754091852234798) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 127558314950692) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 76969840771084) (lf 3490077) (lf 3490077))) (node (node (lf 87971467575444) (lf 1008926176385433690) (lf 909834883042984004) (lf 87971467575444)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 129757338239036) (lf 131407344877774) (lf 131407344877774)) (node (lf 3293515) (lf 747678906030800916) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 13086605347) (lf 945853783786012708) (lf 2617319431)) (node (lf 15839084684) (lf 85764994203672) (lf 15839084684) (lf 15839084684)) (node (lf 14430036119) (lf 1135043453861691504) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283625) (lf 7231790284410349322248) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154255887) (lf 878304192388087836) (lf 7231925408891845099558) (lf 3154255887)) (node (lf 135802102669479) (lf 1008892084880785436) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 122605478903828) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 891787497708158984) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 107214598438966) (lf 882806688208945208) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 117653516124206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820872) (lf 1004418176765280294) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244331) (lf 882782497342455820) (lf 3244331) (lf 3244331))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 9003056050843736145988) (lf 1826977)) (node (lf 130305886871693) (lf 9298276005921082507318) (lf 130305886871693) (lf 130305886871693)) (node (lf 7718199347) (lf 1099000917779185732) (lf 7718199347) (lf 7718199347)) (node (lf 3539287) (lf 8560117993903508357140) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7305658333200028598407) (lf 112161125400592) (lf 111055640952868) (lf 7305658333200028598407)) (node (lf 6863008549520194945170) (lf 7516569624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 801715506838388744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 909801896485879816) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784712) (lf 1116982328255512604) (lf 8707745999584586399782) (lf 1224996691971784712)) (node (lf 8120639513) (lf 9297978754052024352796) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 122609506353172) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 936857583271591944) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957988797898440714) (lf 1135014320964337722) (lf 891820483057057852) (lf 85232590957988797898440714)) (node (lf 127008023109831) (lf 138546787516462) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1099000916034355242) (lf 16846266603) (lf 16846266603)) (node (lf 3473719) (lf 936859782563315724) (lf 3473719) (lf 3473719))) (node (node (lf 1843361) (lf 810733698323546128) (lf 1044949476316086346) (lf 1843361)) (node (lf 131405666967755) (lf 113257214492744) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389300) (lf 1044946171204460618) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3514795) (lf 8707745989688981749780) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1044916484390486036) (lf 1335431)) (node (lf 1035927981061849222) (lf 963869282075574288) (lf 1099005866386817128) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 963882477960216652) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798647) (lf 127558314950748) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 107214463729688) (lf 114362765885476) (lf 9597722763)) (node (lf 64325255864357) (lf 119852807815192) (lf 64325255864357) (lf 64325255864357)) (node (lf 12839366271999406604316) (lf 1098953083654496264) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792889672658288700) (lf 6789167505832317108232) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 123158389325870) (lf 936849889508655154) (lf 1220629)) (node (lf 1126002723126591642) (lf 8043744272225569259548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906676933) (lf 108858027065380) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 1062924286098636808) (lf 3227925) (lf 3227925))) (node (node (lf 51131384602653) (lf 113262784806990) (lf 1098993765584617532) (lf 51131384602653)) (node (lf 99739700883462732043010058) (lf 9150503893848021368884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484325) (lf 1099000916973879352) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 828743699055018004) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 801734195516096548) (lf 2483200005)) (node (lf 1400875) (lf 963882476215304208) (lf 1400875) (lf 1400875)) (node (lf 1613973) (lf 981902374027870294) (lf 1613973) (lf 1613973)) (node (lf 70926621122617) (lf 936825697433911304) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9887797112474035109892) (lf 10939662360) (lf 129749620588580) (lf 9887797112474035109892)) (node (lf 134152768102548) (lf 119854284357656) (lf 134152768102548) (lf 134152768102548)) (node (lf 1585337444088922204) (lf 909804096918732812) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974959) (lf 9002812823478508863496) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 1116991671687995444) (lf 1062963873214988338) (lf 1677910035)) (node (lf 1597507) (lf 1116991671687872558) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 134155384815652) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 945832893064970252) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 1117012567442522202) (lf 945870284111102020) (lf 270359)) (node (lf 59929625469003) (lf 918834384642572342) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 909834883244310596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 801722101559345172) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764917767) (lf 13086425104) (lf 101159096746020) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 981870486713761816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711950551) (lf 127558314950719) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 7748299118475156291592) (lf 16712114361) (lf 16712114361))) (node (node (lf 3154239495) (lf 107212853280796) (lf 7231952430489609371686) (lf 3154239495)) (node (lf 1107986675685179542) (lf 6715425576528734748700) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 106994141370981130044981282) (lf 801722103908155412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 74772965195784) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143619751945) (lf 1135014320695902262) (lf 945870283305795640) (lf 18143619751945)) (node (lf 13758931077) (lf 138546787188782) (lf 13758931077) (lf 13758931077)) (node (lf 136355080093924) (lf 1044957720237375526) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440943) (lf 1062926485121630220) (lf 3440943) (lf 3440943))) (node (node (lf 1237135) (lf 100059182202896) (lf 8707773038774536716358) (lf 1237135)) (node (lf 130305886822541) (lf 1135009369000837178) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515)) (node (lf 3539291) (lf 891794094777925652) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1677860873) (lf 117660831105040) (lf 127550328635428) (lf 1677860873)) (node (lf 8929061901273685835922) (lf 98960878764056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868874) (lf 882780300131205128) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 1044909887320260616) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 107214463729710) (lf 1098969576328888358) (lf 1812111379)) (node (lf 16711622837) (lf 963856087936204828) (lf 16711622837) (lf 16711622837)) (node (lf 8929278100447367282850) (lf 122605479362580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 8707754990291166740488) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 119859854393416) (lf 107758314094652) (lf 14698127515)) (node (lf 963883583311200390) (lf 819754095744565300) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 1004411580500721714) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 8707773006888699510796) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 1008892084880637968) (lf 8560235117180634153034) (lf 352291)) (node (lf 131405532717255) (lf 117655261069384) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 115462680338514) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3309923) (lf 8560181044298291658772) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p29909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e4203421b8406086a110c2030441490e102924284ef081c13b427b840e09ea217c34f085d0866101821887070d2c1c14459896e116213fc20704fd09e6103827884fb081c13e424d840a09321c0c34b07010df61a5837c86ff0d2c1bf43b1869a0ec21d9c34d0765121e25a8486890712d42414481896a1202242c4b5090948ee1a6923a899b12cc266438586960e120dec20703791ede02687b6a687011c986813ca5bb040413792dd025d4d060b3933f8fe21ca641a8728843b150410e533d80820d6299dc12f26734bcc1ac4751906a1d423eac7f70fa91dd641a8774a66f17ec1ac93358f3220a2999c72310514cc629f85370ccd4cbe0c38090870b01d42a08384a65b081c33d867504fd0d661a08358a65713bc01092c2a65319e4355532782e206aa992c5170abd1ce63c88738a64719ec18c44c78956131a990c7f1106720d4419531f9dc239140d08e62a6374c6c98f81a5034e38ba98fce610342390a98ec5370ab54c6e72a8e3703463b7a98cc06926054c5e1a08041025a4bcc1ac531582f6030c0d95313918e01fc4475311954a01fc51d475b8f1e1d6a987c0190042021a986c01d010d087e034821ea61714fc29d86da84df080413753098cf60c6a983c56903fe4a62982c6ed06794c0e023808ca603080c29b821aa4af035c19a85ab0dce4ad42e2875da4ae1d7297fc0d704c14bf633d831c9f2305f40dc4f7b8dba17cc34f4f6f83fe02541234f659eca3dbc7b583bb1f213dbe7b28f7b07723dba7bfc38d0a0e0d627bdc3bf1ecb3dfc7bd83c51ec930966128c31091630a297dc6df0d3d47461e083bd23a14be601e835aa5ef07fc04e824686b714341ad46f5879214342b4834103fe025401e86f48f331fac3cc526d820600fc154927524da04b2391c7eb0e454bd61a083c7034649ec95392f38f361c963c78724a5e30f141e38e46a5df0f1c77752ed89d613b434352458a824912975c6f103ee0cf2974c6ed0d594b9e2d5833701ae097a40bc83f1082205a972c4ab0dce1312358c0cf01861ac4036802ca5c7142c01a9290a53b142c94e52e18a1e15a40ff8095252a091496fd2510e894b763b3871ca5b74b1437486da8cc70d2c25c84b70709195632a86630db54b6604e82448ecf20ec3b350dfa1be08bc114902ea1bf437c1129060a3b34b64289850f23b14b66847850b2121180627f86010b494b5e08e842e85970cd416552d5806e0d5a10ec20300ea0872969c2cf24894b4605283aea59f05fc0bd83aea59b212c3ae52cb895613140d492c98fde4b1e4208732a55f186495752c58cee19d427f52c384060872960c0a5076149161019244a57f1464304855aa57b146432e855aa57719e435652b982e611da95bc5ab0b894ad62d5821104c14ace05283b29f0f4acc8e283c71f0d4ace1e283cb1ecd4ac67c19219079247023fac7f70fe94abe19a82110b5609840e482cca55b19cc0ba830ca557013c1b152a98c121aaa0dec5e9023a09ea0ddc1bb03a206f294cc4df2532165a953c295020204ba952c80b0e8d4a8e3e7884b0e4d4a8634983cb0b2d4a7e3ce879286a70d041a9529d8d2a165a94dc4df2533202441d87f8a52f1a4c2fe529583f600ec10652938ace164a948c1fb251f0a94106528d86820d6a945c5690b254a261ab92878b2e4a163ca880b905a202a941c2a50eab1a542fe46fd8dfa209c2fe46f5848e1d5437a879306b54a06319815905b91ebe3d7883b0f2549fe0d180bea4fb1ebc41d8744a4f71444020835aa4f3179c342827ca4ef040c09752758a260aa4106527383d6073c261873b10961fb2938c3470b96040c212526f825e49b63a4872190261c82935c7af10761c22327c64f0cae1b6a934c04d06c5499e0d183cb018149960a2861724c705ac930c64b24bf1cb43fb88388cc30cd40a18619059a192c3b8884b105d024633c8482811f0244008808e8b33194c33086da8b2b16642688594a4bb043409e52338ace0efc2cb410d821e04340f146b1835e06c406181e3021a48ca357c6af0d921ac2919c20301a200b40d781b12465496e039802ca47f081c158923e880b12e420247a58fd61e92927d24f0ea9496636385c51092495e4258814a4ab20ec3d7479d8dea1e72821c5690ace410a928c83b0ea920162b492508f931bf43e446f78dee20123dbc51b0f6d1dae37e876a8f3f1bdc3cf52538f6620b43e352519012165a927c83b1011493636f85c48f6f0d241ed83628e031c043db47698ed21d5e4168756a49707bc255807f098a492607c87178fe6055e40e871682a7054c0ab802c82a305540a8802ca48f19e40bf8482a48b01d410f5243814e0932920c2ad022209ea91fc1110bbe09ea91ec1d303b206e291dc17b02fe0eca91cc6cf0d9a0d2c1a68408a23f48e491d911f051e459a91dc29b0506450291cd12722920a248cc523783aa076c0dc4f5fa2e20a948354f5b9eb63d7c1e391a29eb70f241e28f5aa46b48e491d92369ec348d47b08283052e41527b0d127050a41e27a8cf511e6e0a4c7b0523ba476420c142912ca47348e414d8283052e417291dc289053e413a91bd237247348e414782a5209948e6838828b224548de82f911d0526454291ad11f20ce0a2c8a4523380e2078a1aac34106a948c69189233006200d47945233a462392c01d8e2ea46300cc01c803f1c61) (ReplayFast.packedGroup 6 0x2cfa9d3c0fd019e1c4e5dc8a25167e1b9c0f881f30e264d469d1934684271bac109462b8c561b6a953c5b107e1178e2f186da974b16c412f4b8383e63e4249fc03d017d24f603580888e27122c2c5d2a7037103f69d38a2515da2e945cf8bb901fa126c2488bbd17621bac33c8b910b16161c356458b83d2154c04185c110424d42109c67b0d5903f659f8bb9144a2bb45d28b9f27522ef49d392eb05c607a405b80d701ea1c4496692e70b5620d438c881f0e264b1c38a875102ae24fc49e8213151201fc5c88553256e170411e86b90b0e162c07e8b83275719ec97440fd866e05c412081a90e6603f409186f30e8a08329d4cbb9144a2bb45cf80b703d21b7c2c68b3f2523035c2d59290a74f28945768ba5173e2ed45dc93a583d202dc24b93470fe6055c07a937981ae2cfa9b2c32526f12eae06b80f4974b289457693a517224d9438887bb174a2eaa9d2caed176a2ee451293a7177a1bb49d293a18b464e829d2c6e703d24e9426153a783d21b849368bb9274b2cfc9d1c7f3100e055c3f692cd01ae16ac95b8835045a03da9d0c48d273f1ab433c8bb0a73b08fc973539b8da60c729ccc171272f19bc18753958fa2114a9c9c08101ed4e4633c936b82fe4daa9c7d3550b854e360f880812717131c99f816a8197032c09b81b4a7131ca438a53878e9a1e6a9c2d2cd0e214e0e0a882dea703038c1f9537f8d0a121a9bec62126f7053c22953798cde05c419984990dc207ac25587ed0fde1df49638803061e0c340d581ad0d421a7c8e880950ad2173408080b70b26202492887670e7e0914137861f0b5e1d0a423c04b01a11ce639c8846a6ef0e9c24053758a6e4b0a9b9c14502d52eae22d8baaa6e307d4266536f8a820e0a9b6c66d08ed4dae1d38484a6d3143c9a292a50b2d4d9e1d480b0a6cb28940f4808326a14d8e1d385c783121a1424245c18b8e1adc2e05361a6ae03da9afc15701ed4d7628c855ea59306b496484c2a6b719e42424ba588162e945dc80d926b316a41b383f2a6af055c3f984c6a6ab4d2c263535386ce0e3a9a8c0f701f2036405b8ba508162e7a9a7c5a90b894d36261934b8fea207a97fc083167e2ee406b86df0aa64adc97cc82101ed4bd62a992b6a5b316c4130421f8a6e087a96ac0f710421712965c7c90f2d4ae60b5814517554ac6097800b017d4abe26186a12553200c3f7475b8eb61cf2953c17f1761019e032806703c54a8637f873aa49349249a35297839e1fea948c0f50b86208638d8820a513006c04352838a224cda93ac517263949ce3368812a4db1b8424c84c2a4cf04742f4827ca3a31a7c28586a08d63012c35846018a3a18027c3c4ab24e53dfe1a0928890ab07ac965485385da4aba428c03924cd213e2859296909b144c941484b8a164a82330c2ef0cc121267c392b090830f0c8e8483f87924be241dc0371efd20d619b92fe905b07ec936435b86820d6a413c34125a9207602092f4903715c496c4813895a4ae23fbc03f24e91fae28992908fbb010495347918dd24aa212fc33704bd091e0ff8246848b07fc12243a5868a0e921b6c34306d90dce1a18372859b0cd41664261866e098212dc33704b50e861a283a085930cd416442c7866a0b1a12ec33704b908360fd820c84e30804138426d840209b21abc34106ad108e1a3842286df0d0c1b7437186860dc21bac34306e9107e1a3841e88430d1c2104477895a11da1f8c4b107e11cbe3c8872e8f0b1e443c2477b8f221dea3b2c7910ec91c6e3c8871a839f1fdc0e747378fee1cda3dfc7f70f7d1e3e3fb87dc8e331fdc38c472d8fee1cb2007c78f001d1e363c7878c8e9b1e3c3a6470f8f1e1c3a3b6c78f0ed91bfe3f586fe8fcf1fac3f3470d8fd61c323e5c7eb0f951c0e40e8702900f207440d4761903a1d823a9c81d0ea51dbe41a876e8fa320d43e847ab906a1eaa401c841107d1dfe420877e8e87212c3a1470590961c123ecc84b0fb11f3e42587ce8f77212c3dd477d90961df23b8c84b0ee1200640988268fcb204c3f2478990261e220bbc82d02ed1f8e41687e28f6720b43d9470b905a1c2a39fc83b0e7d1bce41d86f28f8720ec3e146c790a21b1a3ffc8550d8d1ff642686c68ff7214c36347f9909e1b1a3a1c8490d8d15ce40385728a5f200c29744df8ffa137a3a0c7fb09bd1cfe3fc84de8e7b200426f473b8ffe137a0e7c741039d1cce39f81ce8e5f1d0c0e747078e7a073a382c73b039d05de397817680c71c1403147038e0e018a007c703001d1bfe37f800e8df71bec00746f98df2003a379c6f3001d13160f584ab098a1fbc420873302e206ac41f866f0d3e1fb4425877d052a0c329a4c3f507d14a3e0fd850b251d0c36199830c861f0ccc1874475895a11d2226c4af089911462578450889f12bc2274453895e114a1f9c4b107e50e7e1a2839e87470d141d1439d868a0e72212c3470849130e25584c2897f12ac25f44c189561302997c4b5265d024625a8090843f080c10f52d38a824b4a9a3c1f125c94bde2b892f6a59f0d3496752d1869a4b4296bc5e925ad4ace1a692b2a4f70d0493d53458a1e4a5293cc20724f14ab619992aca5830d3496052ab86924aaa934c34924d1102625c840886c70d241b1447f896a11fa1dac34d07690ebe1a683ae875b0d341d65241840e4902201c4b90805100625c8400880f)) (q (ReplayFast.packedGroup 6 0x5304793850f2985530602494c51e163a0c0278e6702060d7c01780130af20ecc23294c10f86109426994c3a95e3b92a60c0491d06013c7338103005e530c38e94c1025d5316024804f1cce00bca6294cb1e41533632a855ea997025c08181a30782119c097871d24aa1f0c1d194c989b21092a63c5d30bae0c32a62c049009e399c74194c385463b92a60c1a31e411cce3818732a4df49bc9a254bf8b96040c0d18467297b49dc21294bb8f861c72a5cc5cb0206068c4258809101e20343e187230fce20042118129028a142c2e5810303461a4c4278129094e17d415093daa96f0e0c72c54b5884600241b95453a8a6107aa22c513054a511410654b3854e068493b54b18cf211faa57c2a3034249bc10643b18af20ec2a27d44f294f025c2b394a6a95b14a41c5805906e152ae1538755034220a43919276a9530b3c11054a787860e82a52c2cf04f5528e3e694a18e4a04b2a4fc63327d1527627184e107ea0e04a4dc01b0761526601d80351c71525e965928ca92b1454a49c0430419524608585d708495146a2887faa91f0eec2b38596a91b002c138548b90022032a44c3c506b5016e0fe809900b6003aa43c467084952163a687f6a90713b4272855ea8930114a245481802a008c0684593a51a4a142c9547f895e108a3aac5cb0ea951361eb944ca8ef202ca3b547d8ad2212aa3dc467074551e60d19428a8ef0e8c05f8493246551d634c92a4a8e71e9439d475b8ae21d6c97b54718eea1c1aa37c103034a04baa36c4eb0b4951ae0d38330a8d3044413f5467828a4f94a32d25f02cd518ea0a875d106951862bc92c0a8bf13cc309545d8b0a02bc126545b80220d8aa2cc5710741515e27583b0a8ab119c58754538f921e8aa28c4b101c6073aa27c3eb082151362bc92b2a8971a242fe52a58a1e08349529232a8930224a23c01b01a1505e94694170f3551163a5870d017d510e9d9820c86db14a41b6544180d60e0aa1fc09d0ae20e8aa1ec097017d50ee0d0812e8bef1d2440085f6a87304742f4827ea86f15e42d2543580920d8aa19c51b24d150c64058590a85f0f7c1b147ff8eca1ffaa16c61927d61b8c3bd542b825a4ccc2fd5429812a02faa13c5691edd1c2e3858746a84b0e2c294805906e54fce02193f2a84714d41c154218bae042c2114a839506122c545541f900217eaa0ec8010e91506e12886aca83317ec41594178e9a0832a0ac5ab0b85504e199866f0e852e065708b93064a2e022f1c5e70bc550467e991670552419aa07c52124d1503630b8642a54f038c953525b83c6045c92d540b828a1b940f7940982ce1ca43f884c6a80f06243428482a5531b84954540582e2500e337830ca80318c417053ff8dc2122c26153fd83e2131a9fdc621029e0b329fcc1450c2e11423c0c7750f014fde3a6873ca7eb098c2f582bca7e714541ac53f18fe21fcc41988070c961afc2de53ef8c320bbc32253ed83d605cc24692c8a7d70bbc0a1861905994d3e2a8934ea7d3056422c4a678916299a9f3c1ef02d54f9630b8646a40b3d9442091b70792481208bc11b022e078a9f1c553071d4f8624a849709122ca29efc04901194f76204840ca7b71b949c5c1ef27154f660be81e2a7af05f418e537981024de29b3c0e526cd4ebe0a793aea7ab05f498453d383ea3e422b0c56109c2158a936c0b703d249b49e8c71701e94f3e9d880f4a79b07c49b053cb83d20494040938902d94f26383872902c54f1e28e8612a78b02040b553c3824a079c0d553c183d649b29dfc66d0d414e7e9cf81aaa77b033c7c841b3819e06ca9ddc265255909de0888276a553130c954869e8ef71dec3ff52af8dc24aba9dcc27704ca44a29dbc34f069a12029dac1c901ed4ebe31082caa74b007409e5395874e4e929a8d35102d51ef69ca87bc8f831cbc3e053a58d921b3424281db08094e8639c81aca73f1cdc3c153518e521c1a875c0570a564a82262c49909892ef605d870f0f351a0e035930284971a0c125831c9773011c033802c976b4aa42614b9f9dbe43ac112907c967f07dc9d04aed8dd61332512c0d30e09113e0a284c7089e1c4e3e887f08b173c4473c82271d2103f65768a2501fa2ee459f858b0166033c12a8b9f0e262ef43b586ed176a4e7c0f886e726a11c4e51286df275e4dc22c5cb3f17722bb40f98a2501fa1c4c5de876b0dda2ed40f886e727464d1c2c593a9173d1c4e57681f301fa1c4c5da93a18de2133297fc1ed172301fc07b4aed95da03f45dc8b3f17222ef437692ff176a07dc26652ff944a07a437393a527462e7c9d093469723289457681e925fe2e429d9d38706b14dc62c692908ed71bac9b841418f9e1fb4263413f828204fc137876b0df54e5e0b8939682f305e40bd802c8b1712242c55397864a4e5a9bcc14302d54ae60bf81b881fb28949d780fc95131c6c3d640fd944a4de407e92eb05c628945c8808301ee1c54394845b25722a229d8c1570e654ebe0f68a88a75b154c04192d4a7134e2407b539f892a12249cf8bbca74f05e409981b6a48f131c99f816c97631b2c36886ac81fb2cfc9d38bbd176a2ee43738a2503e203f40f986ed27464d1c9d48b9f0826122425c8bb102fe491c994843b036d4ea606785a31f2206e4356817b0cee093412b53a7976a2ee43738a25274e2e7c24a858d268e1fcc40385c30b56) (ReplayFast.packedGroup 6 0x1f243d987970746000c1ad466380d6198aa22c567077e119c1ce5443896e12e412246fd8dfa1e5a571cb9b15c612345cc536f877a4a326d9c29b1b654cce21a8d02a5c313cc217526fa9421e6a7b7d2d107a23822727c0b304ad1d5e25a84b9089702bc2c283b48893177c13e43ed8346387a070c44b08920fbc1f6929681bb037407086f28367393c3ab8f6f09662b1470f84b515821224559805d03ae07740d94e4f8882393a7b7ce1f096612d43ab805d03ae07746d981b90d3209547134e4f9c3e1d5c71584b3096a01740eb81dd1b6606e434b8ac1158a12240678ab2997b12dc25a85d4996b12dc25a84b906fa0dfc275801b076931ae1e3928c8eaf31ac36a86cf0ead324e170830098d71b5436786ad1b66387c25981d703ba12d468181b7034a298452f84890b462972632d3330bf9308634b8db280bb01746108abd09322b02610c48d09262b125d2c139036d299e2208d02908b1c0c6fc47fd81c62e923c7c4b7096a306c2458c208eff1b54367875b8c221aaa3acc5d508891d5e22086aa8e7b07ac399c65509851c7e0218d368e0712d425c92d10ac633341e48e268d47168c974468d8dce4d1c32ad34b0b891856089842e8b270a8ca494361999a0d84631823319510d866548043195232d41b085070b26329415194428bab0d3c96b45939952089c98c8caa8ac712d425c84778af20eb21b0c4b709720e341c38c63197a0916035837e842b1b8435141978d0a062418e418f8ace14342c9414d8baa19bc138406380ea4dba02eca5f14ce2982027c049009e5304031805d1c9605341538e70829b01240278e4b0206172c1af802f0026063c73b83b308ca10943e687250299063e024804f1c9600bc122414da96639c202ec063298208540a6805d0552172c1af8049005e004c9a2926f0e8a068c92a87c3084a11941d98f05289e3c3a02ec02f042a5304289814d295e0aa40fd85cb00920d1c3fb882d0e8a1d2c3a487c30e462004212842324ee17f42fd84ad028a065c0c781a30dba19b430b86a1108621143e8878f08a611dc04b86ff00ba324c0e7414d842a530428980630b960d7c024804f005e004c0a694cd06c1053610a94c10a26018c2e5835f0092013c0178013029a394c14f83618ac608320a6c013009e0124031821529820d7c1b0802f002a00440a645638e8a1f0c21284650766396c2338e60829b0534a5486151c9905366328c670a2607ec2e583470a4a1c0c1d98e5b012e158c140820d1caa1d143a587490f861bcc39f870d10021094211856b0ade17f42fd839708e205343468617288a02ec3fd819b01aa073a2b1c52509da31a40fd827d04f60c0c167875b1c9a393c11383111cc614c432a85628e07144c2e58465084a1f343a6871e842b013c024810329821c0c02780490206144c2e5802f041a1d2440085fd042a1a5c7304215809e01240818e5480c75304024804f005e159403182150206392c72d87330e8a495430e8e608e67144c38f4615844e15747314215a982018c2e58049009e00bc00882151c96396c0fd8513012e18543a2871f841a1c0e1528e548c2b13ac2b283470f861cfc3798423088e0daca5b457b8bf618dc2af4215a982012410a857b0c2a521430a85130552012410a857b00c615942e5802f068e1f34415873d084617ec31b87030a520dac3fb84eb0e8a1bcc04b8f09264a3c1a381c01109d6111c1c182a900c601240178ef529963bea30ac04900c615942e58e770c2a1f1c3d98e7d0c3b025c1e0947a8c2b012421284671cf915ee0fd81ff1d0215ec7354215809200bc28594ab042a07ec73842158a1615942e583470c2a085439f4615805e142ca5580490e8a1fdc7384245a99639f210ac02f0a1652ac03184eb0b96012400883470f86108c2238383042a1bcc1b58e751dea0aa4a5f8efa842b025c76c40638aca172c024804f005e00441a385790b0a1c0c13186151c963a0473581030a1607fc04a94ab0eae3dbc122821500c61cfa10ac04910121cca031c3470f861bcc2128423029a037c10a836b255a1dfc03146158e06098c0088015005e013c0248361298616142bc85650b960d1c0fd85130c3a083408181090e8a1d246338c651cca393c928873f100221349708f6f0bfa17ec2d7866f0dba18543fe877f06191c0e024804f0e3e187408581031ca118762898011002a00bc027804906c2530c2e585790b0a08343a488010bf617f436e8747101607ec2b283470e8a1cfc3e184eb084a108c25684470cda0e0c3ac884b1d5618740fd809525c21bcc19b85af029a037c10a836b0e061b1a3acceaf1dfe02541b586f28e3f004400a802f009e01241b094c30b0a15e42b285cb18da392c6358e811cd639b4081850b03fe0254a6783090eae091438f880b0e67212c73e471f8206172c1a387c70e3e1d0437c842324ee053406f821506d6065c399475789d615941a387590eae1f2c37f87410846111c1b594c4a99f09c43b49426a987530ca66d4cd05260a5472554cd9ca20aa473654c3850216142bc84f309d6172c1a3827d04f60c0ca618e4b1d0239ac08182a103fe0254a138e6f0eb20b3c3e586ff1cd2108c0308447298b0e0c73a54c38b0a16042be857909d615940fd82a90a260a7c6348e651c9e394ca1382cf0eae39343a0852b299a398aa60c049009e00bc7338e830206))) (q (q (ReplayFast.packedGroup 6 0x15ce2d683e70b0e15ca6b9c7bf07e130e62598be8956b136426a94b48e3f10741b486f28d17510c6ec871f2632353a03cc079078e00f4283928d0f2e1f94400879b0e1e1e4c3e184b3096a12e420f8425001603ec0a4868b18722ad40f781650e4e1ca45f987cf0fe20e1c26386b508a5064e64c88eb0e020f1c01e814d0a0e4a343c987c309b202cc36784b3096e075c0ee86d908ce299c21280fb0326361469f82331942011c2318d730ccd366617a9466832713644758c990e020f1c01e814d0a0e4a343c987c308ce109407d9255012e0e7c3cb87e510021e6c3878d991bf2064c2fa8697046631f26fcc0970d1712cc25b8079008e51ec2fa85fb0d160a0409e818d0172127c06c93cc9b3313644758c990e020f1c01e814d0a0e4a343c987c308ce109407d8797100202cc0eb81dd1b32011c0c985fb1a6f0a0469b4d9991d6326438083c7007a0534283928d08ce025c3cb88010f361c3c25984b7096a31bc1c68c0328f613642fa8499153e01fc05c4701896612dc6e0947b1b31003623383450c3a1ed438087c90e7600342124de9896e12e429585291a960e146de4d999bae10d46e4814d0a0a36646be8d1d044e08cc1188d4b190236346f2c0691ba30b3c10c4d998b96299c3e188230bea360e34b8da29ae70ab469bc1b902791bee1a28a6702161bea681c0690119333625b84b91aca0e146f64615896e12d430a4cb5822209f264cc43f016612cc25c8c99082a0f8a64cc4b30972103c7024c658966317e25b8462979b12dc25c852b0a52356c1c28de48ae70fc43df857291d705342208cff19e60f0404b88eb1a0e317c21b8ceb0a0e00f4635879b0e1e2f3262fccff0166075c0ee81b518be14741e084b519f6119c6328ce10bbe335c67381a7161e2b9c2d182970c26197c6714c6594ce1f343a68cd716160a2c6734c5f812e0f041408cd700762c2c3a5870d179b02fc5d1c1a719cd2c2e284929494cf119ca4848eb812e0f040a685030ace23ac67d843719d600f494687930f361e5492a870f28ed23ae2b383450c3a49543c9883f108b10f467544dd8bbe0444158827c87db069c05f41b3859e48fa0a6c14d14ce0fb45858dd11a6e14540d98ccd007a387c63581b31746387c4228d0316163744666803d0f361c3c26e80bf1ae6025c4754ba3888205321f6c1b307da333258dc79b0e1e02fa26ec845036633345858dd1007a51e20d9c14d096a12e42198e151c3e06cc26e846718c906ce0a684411a0606cc25984b708c6197c6cc81611932173e022808889bb05342208d03036612cc25b84dd08c6197c6cc81611932183458d81e10db212d425c806b00d237a416f8367179a0b9c5d144dd829a387c2198e151c12389c6fc84671c12389c6fc8b0b1ba205342208d030082387c42283550f261f0c92a81b3163605142198e1502060d0462f84b3095212d421284d909ba173c65a80dd0746026c6c184530fae300c0f7872e9c4f12d425c83d125a1360e0a684331c2a2c2c6e884411a06010470f884506aa1e4c3e18103084a13741a0879b163632d41b4800f0ba6134c26c81b318be12a404e809b1ae61f7c1298e268fbf1e5440587970fca1f7c24f849d03ce1a3c07047df83de1f7c0704cb5829a10cc70a8b0b1ba2110468180411c3e21141aa87930f86040c21284d91c12495425a84b9182e0e741e88df8963712d425c8b1b18cb3dbc6fc4c3d8c86308641987f896372c2c6e8814d0882340c70f88450866385408184b7096a119c2108c1b289e389c1ee8e08908b2c2c6e883b707722112585c43d029923ae3ab8df88fbf1b9c370858e8e3f018429683708e07172c6329276829b1c7c6e8814d076e1c0c6fc83b91c3d1c7e0a68e090e3e1f6c666471f8e3e37e41e08e1e8e3f0edc2b18e270796387a0a6c14d1ba21c7c70487db87b61e1625984b9081d1c7e0a68dd11c561c7ca218de9199a12dc0eb81dd096a12e4218843f1c3e385468181b503461e146fc846716362c7c1b38b008f0b10fc68184311c2a387c03c84b509721e141d684e328691e1601c875707a635cc713856929711c7e0a68dd10e3e37e470f8ccd03ae077421f8d03036a068c70484b709720f345858b0d196a2bec1b38de88e3f333464c8031029a374471581b303ae077425a8345012e387c218843f1c2a340c0da85cb08ce040c0d188eb1602109403e86fb8f921bea0a6c71f02990f5e990864a829b05340c9c4b3096e51ea0a6ce2b029a172c0c98511251a1e5c400879b0e1e17d470f84b50972119c24986931bf2389c2b183d70af20ed46668093017d05360c98e2b0a224a343cb88010f261d9c3cd81b318be12dc25484b51c2a0d3c96b8d8326661734392851106820a543ee81010bfa17ec0f38173029a09c4137849308ea0c940a187db0fbe1dd43c2872f27d6016c9cc41939c561444946879710021e6c39287930ece0d040d98c5f096e12d46108e15069e4b5c6c182010b9a387c21a8d03052a1f7408085fb03ce064c1378c3d093217f261ec4b3096e12a425a84b9187a30e40a793f901ba1f443834c219842387a9a0c14503de1b849a084c2984330847154db385ee4992610c511251a172c3cb88011b6630842fe4db38a224a343c987c30b96109408181b3083e1e5c6d98c210fca2004288849d281617d2a3dc63708c5513e1dd85670f8e) (ReplayFast.packedGroup 6 0x3b42188d4b0a0e152c1c384311a9612dc25a834f25ae351425984331aca0a542e6947b266d159625b84b5020604046ab85d51a89152e0218d0c870b1e943a540ed870a03b2295c2a7108903b625b84b901d914962b285670dea353a1c2c385046616b21c2d4431bba12cc25c8414820f00fca5740698a8a149429585290a961c042d6866300d201e4083856b070a0a4c31e456b8a4a14ac29487010b5a18e433187d680d314ac29487010b5a152c2928d4d020e0a4414e838500d215aa380c233020d0e1625b84b90709152e294852b0a4a15142a58de90e3e35343e085ad0e0210fc03c47c18092340a380c0330a5214ac2a58de908621f0429585290a4a1c7c6d28701199a133c5e68845834a1a5c38147018a9610f46f4454b8e0214a4295854b199a1fe632f8c648a971fe402084cf09ae152a3fcc5290a56133c26b854500f2041c2208043199a152e2a58549266d1f5e6a6806980d252a21c2cd7f070a35123e0c4b70972355c1c28de08e5f151425e471f896e12e41be47018a5614a431cc56b0462041a2d6c4b7097232141c28c728ad712dc25c8d8f070a351a1b0c25500f2017c1b0843f1971041e25b84b9020d12f62208078886f0b3c13c42678a3e0134a17407980be329403c82551a0d01e602f8ca50c72053402f8ca504ce01e467587db19ed099e66b81fb0ad6099c68484bd029a16b428483450e761e6467b843719d6010c1dd8356886f017c3ed8ca484cf053421b856b04cd1bd625a84b9014a0ed22b5c5670ad233cc3ab8cdc886f01e44224267829a335c02f8ca5096e12d42b58cfb069e4b5c21b8ce119d618e42848cff078a0d4c3c9925103f616b41a0873f0f361d34284824f2926337413392f68ad7335c02f8ca5029a15ac422468b896a12e41ea92d08ad715ac31cccf31c4e33da2b5c043068e14240fd85ad07760d5c3c9873f0bae338411882270466338c66d8de518d112f625b84b50b96173467d85d519c10da60f89248833b38b471186991b71052625e8b3280bf017c0a4856b0ac60f4c0ce856307a60edc1e7814d0c721c3c3cd83691b8918e625a84b90af20ed40498563076e0f3c70283ed1b5515ae345805f0eae33742b5814d19fe0f2c2b485ad0a0618e4684843d19d600f403c8f7f0d32339a31cc3cb0ad207fc2b9869319d610c467d83470c711a2e2b5814900be05343ab8d111a661a2c21f8d1c8d170f2c2b480950a060d0401e85731a7e10d4696883f0dea1e4c3cd879506061f0c387880b09ba02fc2cb8d1309265242338c6930be918f62208ccc8c73172c94c4573868251f4942883e8ad7052469d44db804604f2228c3cd19ed01e603c838719dd052602f814908a112f6627848d18a511463ab8e4e8293017c2b183b7079e00ec0a68509097a1e6c0a48450897b12d402f84b90af20ed401180930026158c1db803b029a1c3c3a680bf16160a040c6813d174633fa228c4b500be12e42bc83b50046024c009856307a6053405981d703ba33ac6e684510e1a1d2c69b8b0a88a30edc01d80bf034e368a226c11102790fbe58d928c87374954a5343698a0e05220cec03d1a39064e1618d4a82930d5c1c683871bba510c64641078a5614a4076cd0d070a348203cc4b709720e341bf806b18d1017e0a684b7097223ac03c8cff19e603b402f8cef070a510c66d822d18d1017e6848cff19d6141401e8c6b0f2649541e080970166075c0ee81b500be0e8c2b7856b09b613641cf8345096e12d41c383ef02922fec282803d18d61e4c1b481070de5052620c8444820f0524282803d18d61e5c3f2880118b212dc25484b519f60d3c96b8ce1020e067430b8192833b11443eb87d10e5e1fe40ce84bd093d017e2d68505007a31ac3cb88010f261e741a28c59096e12a425a846708d633ec1a792d719c208042e685730c7218f439f856b07361fec3ea8671089a11441c3805f06e119c625984b7097230cc2468b188b5b12dc25c852b0a52336c1c28cee8ae717340c9c5f502131a5c67340ed9a12053428283c1096e12d425c843119f6119c2e58cf701da33bc294800d0ace341c1ec8c1b182e0d9c5f340ed896e12e41be837f09c214940088363001a0f642b38d0680f310fc64c88eb029a10d438083410a0e00f41e3807901da37cc6fe85cb251a1e4c084873f03f63492084c4b7097214ac2948d4f070a3762076c14d0a0e10d408480ed046634b2084c3c7007a18743d7928c81db10d40478c9080f310d403c8df30ace15c470c82511add0376393816a80f3136464c88eb0e020f1c01e814d0a0e12a494687930f361f0c387819318ba37f403c8c89071a0374212800b020a04242b985ad01da19c407580ba8ce31f041f840ed878e00f40ce80ed017115ce25a84b917e503761e3803d0a0e4a343c9879d096e12e406e94ad1bb20e141168d4e81bb19c41c68c5d078e00f4283928d0f261e6c26d834109521a2c55a841d0e3e037404a8572956b12cc25b8bfc8e3f12dc25c841d0e3e003c6ec8057070a353a2b9c0b3096615cc5f4468b8b5a19c41e3803d0a0e4a343cb880109b2122c2fa86390c7a1d0c3fd87ed1ae60704263407991d6064c6fe8c990e020f1c01e814d0a0e4a343cb88010f261f0c3ce84db09b20d0405984b3096e01e433894431bb20e1c3458ab5083a1c7c06e80950ae630e4245947b0be9)) (q (ReplayFast.packedGroup 6 0x4e7a3edc5b50fb511ce23983f0a13707b49a946b5a67e05920acc159293e17a4170464da1360e2484646498c9a1ad43244ef59dea47741c691aaa7d31b8424a84bea7a31fc43f788331006191c35d8f7a87e7038c0a783670c420fca9bcd37908c54e66370938aa72b10c422c5379884e527a9a9c08126a54dbea3286469dcf1b942634bcf804600740744bb582b20b8210ac1e70dba12645da8214979b1ef45e6838b02d92e8e17e86668f7b2e8c77387bd218905b60b68bce8f7b0a54154905a8ef70cd4310877b27f50fce3de83f2a6a7051499992a3a54605aa6dcc14305de48fc6dc533b823e11126b9c6e31ae54cde0a1938aa667051495a532184e64c2296bc14319314ad61b392998c2e114a94ac80310614a2637384c69dcf2e8c7d74bcd979a3b9a93fc775059949860e483f28cc3153c3305085871a0e2c842525f9cf242241c690aea493010c946410d821a056a923c61905de192a800c7790286400291fd25f02d547be34c869522e1479628c851b1de546c62138462a35b14b41ba513d87760d6a84ec43f0862407c0819222a0a705ac92f8646a0031cb40b546618dc619827e1cf2323aa0e248f74f7f806a010c7514f6fa8621d1a780c6650ac105b6a668e6705223afa0b4c16d037e05a277bc2a90f49131637084c49dcf42747d2829520a50f5e37283d69c570304853908f077242fa6f9c61924c234da5e7d4cd1d051be673c8df3211105de0a28143179d03fe7808f25070e3bca04dc5f30dba036425881ed0c8e20e4417872d0f7e073ca09874302ce05ac1f880ff013619b4092812700f605dc37c4e2783de18640a186e5098e1fc43948775106632640b382950c8d388e36e85f30c8d387e30c8143252d38563728e0983de131a6fcc013251137ce1c490949bd30d9c9a984530f9e1ea26f2c0331ce53776088827a9ac7358c41b4dd987160e348d84dcd88c2105208bc117085d0f5e1eb84c69b73186432540c18182422c1df908681830eec1e290a2817b030400180bc9b5b4c842634c219842192a6b9c5bd0c9635be41988189ac7201c2de4d5f828a4e2a6adc06b0701355e34b8f1e9aa7040437a4d4f89ca138416794a9003a09fa358c2030d611bee10086fa9a9b07bc9234d478a1a3dfa1f6c09507d919c628586708eab0a9c3aa4d458a1652aa0c7c3bb031d35062d594629a6f07b49bc44c58646131261cc531187123ae0f588ea8faf07c43eb41ad891a06b2699c03d26dd174e28385d29a4300e4a594c6b807a31aa686c50d291d33fe19b92b499cf1b943304cab8a2a32aa559c633156533760219498999b0c94a024cc783ea4ae241fc341107d20ee1a0883a903707fc40d47f783f61fda202c40b080906660cc8d5e9957010c1ab47a58a2a1e92652c5190cb64c72299c5310a661b6a64cc619059531ce2138c5d82fe120a62dc29d05423a0a62cc4ef09ce1562627c07306fd30e62ba851709fd305e29c8380963701bc0f14b19982e2c6458d838b23852c6658c8eea982f305c58c8ee6982f2c6c8d64bcd979a0a4c1489000979b3f0c154913c97472e8c8a382a91f912e8e149829120492c6e1c6838923c92c6678883871ded2ad62f1827c956710cc9f448eb891a130a45ac8b3116a13fa422c7e30f8d1fe63fc83c5077646323fcd17f077e45e23efcb7101ae2932155c26505551f6e2d984fe880b0e9c9ca84cd03a2075424286d308091f5e06b93d1268d1e9602194168f0b07cc19e41ad82e606b2397c1eb035506b60f581ac8e3f1b949f24701807e0aa438146f58b9a09ba331c4b3096a300c5808499180d050637281ef02824fe231cc2a9052a344a2e9c387267916b62458ab28b27040ca43456b8f86108a2a5c2af04f514962ef8612897b1cbc25e85250a9634743ed8d288a9712f40cc823306c232043ed8c8c8a4b1494284803f086610f46e48da31972040ca574525887a347225ec0ed0a8a141c1c384bd0ad614941188d191952017c01c81a102060a6499d45258a8a164c2208079008203b41c3850706b21e6c3a687250ad612f40cc85250b5a152ca4945ad820601046548d190a9650ea2c9cd150a8a12f4658805f0072141c2b58103295e36222b5c4bd01da0e1c28384330a8a331c02f803906b21e6c3a6854500be141c2198d2d0b2636b225ec7f90979149615785248acb34cc0d28d188a97152c68982a31af5152e148828d1a3114962ef82cf04f6007410c44bd833212f4118823506c231ba25ec1991a2a08cc63d8361808a340a0ccc545033201e402f8cab1a1a10d46ab850903f603b41a18069097a35942e5843f1a960e1c2a583590f261cfc29283611ac512f62a284bd0333356c07685ad1a960e1c2a5850706b21e6c387856b1aae12d425c81990aca353c1d7856325a2024c6b18cab079649fa2b2c4b508ce0ee45f3419981da16b46a583870a96141c1ac879510161e6c38787250f261f0c92a856b1aae159462d84a9076e18e43318d4f08ce108421284d90ba60e8c1ce809b1aa60f746b187df0252066407085bb0d1e163a331c56b1aae16b46a5854b01da0e1c28383590f2649543e1879b0e1e18e47138d528c730edc2b28cab034618f431c8d4e8c7b119ca64861c8c731d5ca148d408b5b15ac6ab8069087a35946ad85050b96354c3ed8cab0f0a0f341ec8d4f1ac600362b3800c8ad7) (ReplayFast.packedGroup 6 0x12b425781030841554e1cf9551a4aa1f82089c113005955363ce9424aa8f147c1ec83628e27175c13743a38ace0e8a229d2890e26114a25ec0e30979444e31486da9b6707b403f8db28a8301d42a04fc1aa8e0aa41498fc0a21710fc0da5085a216444c1c58ea29ee73e3c7b9838b070e390c9ef8f6a8c9b5534842864caa9f29fc03f8a188a8315041c052df9cfe3c1c7228ead0a2600ec40d92df0419553673f8e73070e39d2aa5c08501062772aa4c3b90f49551e7d1829520a1506627584e30abd402e28994189fef01fc52d45e5a0423fdc1dc900a8bc317942f086daaa8b0f143d25543953601fc51845d98bb6176436d442b8cfa10aa96cc0e325b155062d8953f842220d2a9ec54f254e1afc32546238c4a188c27f54bf8b3652faa9dc6ef05fe1e126b7cd6f254d4a660a29298a6ab4d5495b53c583da4f12a9cc6e727f954de37486a88ebb154437180d7256e1d7467f55358dc64ff43f887f31066201c32186bf0b8954ce01283b2aa6316ac06b93acaa5f15e41da549386fa524ca96c53d0db554ae2998558aa53153ca3192a6aa4316ac953470b8e1650a2a06c54f0b565484a06538fa41648b42339228a54f1b8c9c744bd8b624a9c25e82608fff12c419b85b10ffe0982930c5a90dc6153c2e28819103e1f449305295a52a1a72a93d17d233a0e3476e52618f7e4982a92c54f0c95548ea8184a6aa4335bc2e2551f8b461abaa8ec5810759546e30486aea9a71b8ca6955198c221aba25ec7bf0ec504c625e814c825704c4002812aaa2f14d42ae473d8dce1cf2a8ac51f07b21692a89cc4718a6124c59555018aa61702380c5130e011d5628587549a8b00e46a2424984925402a74c51529d153662c394d8a5af0bbc96b41598c6605629c0c5b12701038625880e0a4b70d2c92d413f828604faa88c611057d5356a6a9288982f0fec60b550f981230142468b04aa1b1b9426146b583de1ad2a85c3c71ea54c3600a930c8a6314c428d855caa13005c00f808caa0f14c42db466184221982a82c49d2a071f8c3ca4f7787723ddaa7bd4f71e6d54060c2831ca9ff068c097800b017153f68eb822721f13d3e7a78f47044e3e5aa77d08921e6089c8e150ffa45a430411390fea3c348448f0838b1e194d363719466a1fb4c6c87e81a7046653c287ed0ed263e53d40d08faf044a3ee274ace9529de08cc11290fc8a7714ec10d51018dce4d342e1503b8da61b343554d478792351a74cce992202430c1128f229d3340ec74082271d3140ee119903aa9f714e41fd85b69c7738ec1c38e44a3e30e341c491f0a9f315542a98ac6a8b30274a2c54f7a0e60ef483b532fa65e0ec274ace951cfa089c78e54f59e8608947a650e5845e089487254f3845240f2719ce33044e3912a78cf43045a3ccaa77d0bd045a40da9d9d4950a2a010c9d954ed8a224312818d0a5045a40c281dd03b045a430a9c3d495270e32aaa75c2bf059e0af2a71c509245d40ae81590391cfe39a41158e6ea07340e411882231d2d40e6a718ecea05740ac11a8229045e40e2815d0e3205608b483650e38466089487154e98a1a141c86154e78a12143c28a91d4a9cb14ec96154e3844e3a22817d08d205e08b473954e19d5a089c74250fb8b9617f2876d0ed1dc239c41138e8aa1db43b483f822d205943b6112823321d9438629890338a2e1572399c6e70e653a4687090331d2239e2819c229045e40ca870d0e120ce0894764458ba1f6162a748c2231d21412e2aa8553185d409e825822d0466409a825d04b044a434287dd0fb045a08cc81950fba15e089487d54df9db646541c6917aa9bb00fc72b53178a1a4c5aa6dc03f2549536628691d8a9af3b8c8d38233210153563738654a72b4e542314bdb82e605c45ed54d3a512153c32a538f8a9e17129a5c173091a1cba964c51303461c02902d34b0b813dd61c48f74a3771b9c9c745258a3a14928aec3bd22b936b63728dad0e3d071664c81c506193d960f892c890833d94902884107960f1c8dd52c9816e125c964409b85ea185c0a2809aa9a30574382523f828a48fc9f254cf827206ea6f4c0810a9e185c0a28de8a99b12bc30b9296a997047c0b354c98ec21dda39cc3270e7153161519016a987102c59f51dd824a4772a60c5750b4944767e6911d0522417aa5fc59f09fd51e6401869aa35b09cca3c831a80c301848d654b9802e009406854478022511a57cc32315f1477613291dca287407c85e8291228552de12480b0a96b09945e55141a2820a2c85954b3a0f2449c1499198a95f1b4c366875aa957050c16352af8b1a4abaa54c5df04f5528624b8489164d2e2e5c98b8d09162e2aa4cc57f0499524e29c837ca8871b5c22c9443069e1f6a5e0c14502862f02a48c6d30d9a1ab2a47c49b0926308aa43c54f1e3a52168f58389239d027e050809f03c5498630b836724c2114aa3dc265275d51e60ec82dc8e7319b424981730e7151de24a848b17314cfe2f986e5267d519624681731f0d518e6b78648a88710a422c543b84224feaa18c5310ab950be1088e969ef713b427985b68e7306ac39c8f7aa82f050c30c936ea8171fc426153538dba4d4a6b1c6e30be616346b18644a6a707ac9a9442b88560e9c23f5405809604f29e8c17d04e60c6a9cfc203040e0b6a9a9c327093217cc99fd3d109854776666832502e2)))) (q (q (q (ReplayFast.packedGroup 6 0x6ecaed8281019e3f7c4c8c48b092a26427efc02109ea0d2400c834b069a3fcc8038ffd1f5a1e949d983bb0bca0e1c1c494bd0112398a453c441114d3396acd92a903de225a453c6e109760d2c1a6834f114e3f847ef8ce51fca3f9c24c95e7112e4edc23f81ef02de07640ed86d10cd21b4c22c840911d2038447248a78dc217ac25d8349069a229cafb8ff3200e58e444b88ed03de19b426187ef100658dc34d5639869a401c1a48ff30dc217ac0f584c30fe21fbc41988032c6e1a6c35d866d137e191c17b88b8ac6f0a041dd87a51f59229e370834b069a0d3c9bf93b708fe07440ec86d10d9211644538325112e23e4b1b88e8914f1b844ba88a712ce58de30b814503de56349b7543b85ca50ea3b4c5d70ed158d62a89258ac671a6cb18c66f0cda25aab17c337123d58b611f8256ac5716ac48f562981ae243ab13c07f2b7d58960ee86daa92f010c28a83b9292e299a97bc62905b51da60858271860a09c43b492f69a6749543c98d32ac4705f418b5621852e1e92007c00f0f720e929fbc1fb0a1e159c9fb820cac3f1c2492a861cac3b202c6865279a4f211fab0dc6e128c95536aa68792ac3316ac487561788ce50fab0ac95f293e26d2b09c335066e240aac2d585081157deaf395f711f55846ae28fcaac1f1b8c96ac0d90b52154496a54f591724dfc45354f1a9e208cca7a560d86960d3c0a181452c17254cb04d49f1355581e2c385c2ac0b1fec30c861710de527c43f560383a20cf2b00c87500420d2400c834b082a022458c55ffabfe272437389d0abff1b8c37289c4934727544d189d7119226d46f4898eabfb3a6474a869921d946ee0f891baabf707cc98255f7abee2732afcc8d3293e23a2afbc48d138157d6a80808325f157ce17f92eaabe30d2c1a7949f11d20bf444b88f92bdf1b8caf6c5511b6557ae2d491baabd34f042629364abcf579c2498499136d579e478848b11d9579609c8444abc7119c78c55e183e203dc0ab87f32a7152c61a6834f2961577e05b8368abbb07640e981b6abb705fc9db55d9a39e3bb48d7c38b235d5396984867b05621aaa0aac2fd0c520b7416d81e102aa539436d55d782e207ac37288eb0fe21fb43f788330efa4b1c95681ab050e0a549f255d58b1a4402a74c3b70f49539e3d29154a96f459c85982972331517ea2f82a51f95517ea2f8fb3051e3e72a2fc28d054e41721d8c3f507614ebe0c294b687030f341c04fc19f824eba2bac5750aee1b6a9f3c14305de4f9a9bdc5a10b3a13fa951c4e328bd423e310814525464dea846d4e729d2423c281908c8c4f189c3198300aba70c1486d505b9f5e0a3482d548d860a523412355d1828a4a8c94c55cfa0f208bc76d55b7892e44029f1d2890fe21eac9f153558aa61b9c9aa4ee783e23b9a9ddc69b0b7f205c2df5339a67204aa5dac63317694ebeadb90908f030c8c13293bb0f024ebaa29d453284957361fa8540870352741fa83630022004ca2b8380ab97172c80555c987ea0e02ae3c7cd0845571614982a505523efa7e5cfcb05220a8c8964fcb9fd60a2c7e555258c2e5492a38c14328e24b5a927c597249e4bda05fc097034e0f0405f54bd8a2e1692315c4b70c5550ae27285a48be348f4649442d8b96040ca154183830610b424041138206041c15184d3297903e6023811281e703cc0e080f88b1317c42c4869aa68f1aec1865205a40a4d1a0e2c3230389564e3779592ab8705fc95d95c184aa06e2adfc21101ae16ac41a938501ed19562d586e70caa54e2457c2f105ee03f2456c8af115a00b2adec551047556ee1db83492b622102389c10b0e2556e62bc83b2821b04340f1515d9ea645748aa55b79f8244e41488ff8a9db141ca7655b589e213a42ad55b389ee13a42d255b189ea139c2d255af89c20e0aad6c62905b956ae01c81a1017d4d7632d935c87e716c41f955a98ad2165aad3c4b709725622702c4b91c0a12cc20a55a580260d8a5decbbd104d568e29b92bcab43172c212559f8a3e50da174c3d5009a03420e2c2e904ca186433781c5105e388aacec1f3036d07163b8877d0389566e24c81eb255156660bf93cf83ea06da305c0d7279d180e305860309fd562629a837c830f061cac45561808a5582acbc67d2afe12129d0d3a10d3d565628e85a4ab270bf43c241cb8aaa072aac8c2f925d517762ed85dd18b9563e0c4868506355636171833cab1716d41bb8406aaff0d3428e957eab13060c0164df385de37caa99d53309fd561e20084030dae56160ef8458890f076c243537f83124dfa33ec67d0d0213faac1c5130d2e0a9487d52638a2231aa0e5c08505ee072a360c45d0abd072e36081c303961ae49314d759bf655dc6ba5581846634c2abfc57909fd55f62188cc4aaf7095465347cb8f9620a2abcc03b0fd555de25884ad013a15c41d25551aaba5544aaf55758862323a49ec43f19f90126024893caae749544049232aae34b8c6d0556f896212bc5f8556d886a3412aadc4b1095a556aab5ccc5086a328a136c5cd052609b26bac24f1ae952eea5d9276aad3172c25684af083d211625684af0b96557c422841eaabf12b4255955eaacf5554ab2c7cd2ac71d343fb5561814a00b2aafc6930939557625884ad0ace0e721b6c4b1095e0db2aadc097073d4b2e9659554aab3068caaa8845093d555e0d1849eaaab) (ReplayFast.packedGroup 6 0x1a3420181bb01661624463898b1366223c0a280810e0a1c440784589804200640448c5909f2139c27a84ef069a185c45a887f135e25f42d885888d8b0ccc19b8fdf120d1a3625784ad134d190e334866f0cda58c49e8833f12fe220c4dd89bf129e11c62a78df28807576c1f880210032022462c81f509ce13bc1a5834d036e05bc0ed929708e2100c91c8409081653043c282f9044257f2238c8b1028a266a1f8c0210032022462c84b108fe22ac4c5898912fa21d44bf81450dba185c2d480d903da19b42db87fb252e1f543df93f908e20fc22dbc337121511fe1a4834b069e11fc2d883670b6e190c362808111161a3444746c586920d2c1a788c711861a362a7948708ce47a2321c34b069e3bec2338ef88b6f220c4dd88b91bd226fa2d8c4f909ce13d41a484ef06960d3c45a89b310fe26bc4d380810a9e578ca43447f89f2139c27a84ef069a11fc1b388b5136621fc4d785898102153c783447f86920d2c1a68ef4883b020406c81ed028a4ad49af87d2857308541a4834f13ae23ec09c84450bd6116c4c789b513aa185c371854f0c8620dc40392b71255085603d818d0572273420e8215133110764498b3f0816116c4d142b980f60ae445e89c9110e0fcc20e962b1389107636e81e72c1a58bc1a5834d069e10744db93b708fe05bc0ec86d10cd21164a6689aa883b1b740f3960d2c5e0d2c1a784ad0cda05cc0e78e1f0ff6254c30b960887e7035c48f42b985720d241a6841d0b120f8c20584cb0992116c25984f90056008401384f509de16dc074833d05c60be4b09815b0c6a078c36d816f0cd20fcc455898b12fa55bc4bd890b1782079c36e85b087e71a344d989a1124e0fcc4ad468d89f2139c27a84ef0dba1a3445a887f135e266c0f3808125a91a3634688c324c222c2346c1e70d1a222c84d899e8d1b153c9309265010221ea2c4c02b0042009c00c8997115a25e436e81e7121e21e4a988994883b0634013801901a2008400c808918b22cfc1ee932b2bf90cfe1a6834f29e90ae60c68215876e009c00c834d01a256ea05ac90705f2251c10893ea80f74db44538bab042a01ec24c86e103d6130c3f6877d031a12ac140833f016a26fc42c891b066e107408f8123057258c44b58325199a4e5c0b88ce50b9a090409f870501ae220a15cc4990dc207ac26187f110661dd439482b9129e4fac9f3822d248d0ae617c82730571107624c86e103d6130c3f8872906960d3c17b81672682050c7fe441b864a4c9a05ac4990dc207ac26187ef258e0d241a5834d069e4dfc22293b708fe047c0b781d103b21b4436481ab08b20c944b3833d05c64d0203dc349069e4cec24c86e103d6130c03d8927111e4e8c4e8407b89321b840f584c30cda1fc4394944f00f602d40a182ef02cd02d60f584c312064e8c4ab407b8dc212640b981eb09861fbc963866d289e06a405a87ed0fb249cc04b847510061fc43e88729067e0d2c1a782c1293e51440a29299083610740b2807b01d63e1c19b86c510ae248c34691010dfe162429485670e7551464d793a31321513e44586e109861fd4255834b069e219c19b85ab2c094db64538bab10be126437081eb0986226c9d188c2975708541a4834f1756579444b4bab842a0d241a78bab2bca23e25d5cbab0e521fc470a4bab842a0d241a5834f1756527c17b95e503de0d241a788e9028a4cec0b34bab85ee07bc1a4834f088a047c09c81670286234a453c8c9114e275c0f7821506920d3c222811f1c2a1fc4394896385ee059a453c34b069e05140a19614842b08544eb88c90bd6258c41c82f7114d258e3fa8e14914f1b941a5834f0c8e1c7c34dc6192c290856453896309760d341a7869b08fe57dc10a499186960d3c481949f122d08562f58215069e0d3423f86e1132207bc26187f110664db41a7834d08fe17ac10a89910dc206449878bab03de130c3f88729289e249c43382f700fe05aaa27c33703de130c3f888330bd64c3c5d58f8701ae223c17b8649262715444454bab823e0a0401383490032057498d8eed01a253a473e49918dc22eaa34dc6e10bd612ec3348991276e57dc672869b175722e444b889b11d607ac0d087f302ae2eac42f469b8bd619a467286e103de130c3f887f31066055c9b681a10d36249c989888f01ae03ba34dc6e10bd607bc26187ef10061a6c2c387f1106617ac17b86490a8a4cac98795fca6db23e49b682f70c8d4db61a5834f0c2e1864afc49918da619a436886e109560d2c1a6834f02de07640ed84590812264424c889711f2233447488e503de0cdc0a285b18c2e16c24c8c1d10d920084277833d05f2088498792bd1d2919ae18b831903a21b2419e45b18b62514210ac349069a0d3c67286690cda19ac23f89bf11da22e410a812122fe46348cd944f0849258e45385eb023e26444b14fdf82fa56724b1d5db023e1b840158021004e00640dd80cf12c622e4456885f0cda07c426187ef10061a6c2c688c292c7047cace86e103de130c3f788032bb605f4b1986e103de130c3f981570fda047c0dd80cf016612ac0b7817d12c61634aed936d1375258e4b18879066658a47ef536d82de1b8426187ed0fb24db425d83490776105c8e04fdfa9a203c2453c8a702723f7a4c8d5db1322505e06781baa5530d2c1a79467282e3ff64d3949f129d3f86a3c87ee9fbf)) (q (ReplayFast.packedGroup 6 0x74c0ea9443081103ae32386490c320cfa070c463004f13d4277802709ce13e422d88b512fa26bc2a7930f00f6116c4be8c5929620d3443f85b101023c1a060c02700f626ac45e834b069e527c4a982ef028652c44db888703da03043938d371305030644383f3095a58bc3b88705021a32640ba826327aa25ba05ac321091a575a013c44708c6111c05a8395112e01eca5888b900560084013834909de00641a5834d11561074456849110be034405b8841264a3dca05ac39500f652c41a4834f028a030430880b511da079c0708727088a047c4b140e180f652c41ca80b511da079c0608145095e1dc43e780e112360cdc382816f02e225ac9909309129e098c1778c9881c301ec05a80c101a652c41a5834d12fe4ccc4ce94af081102d603d80c1072a038407580f10c2205141a4834f016a1c9c99d8164816b1bb40788611028a12bc22394b1005600840138349069e1dc405a810d91e258bc443817307e61c12075c0e101820e5403d81410e4e03c43b88611028a12bc22394b1005600840138349069e1bb407580b5896607dc97584450d560be433d9613031602d4086817514490506070807b018218440a2839506920d3c07880eb25d6111417194ca81d701fc44340e181820e5403d81ef0dca18440a284af06960d3410a811f1c2a0504a0487f10fda17c417187290fa21f640b9848d10aa059494c86ed260a07440ea86ab29ca19a436988130812190ca3280e101d621ea321c333066e241a10ac611069208522f8c7f10eea1fb443185f10c861c1406b88cc8c8705bc0ba88d726124c8413192d711a517c619b88cc818303041ca8019005604f41a4834f088a17ac49888ff07e224ea1cac0c100f60ae444f8589028a01ec15c8931072a4f14435439592621cac3968807107224ec371953c85730d241a786112bc9030603d828101820ae41ca88bd10be16240f88dad0bd6100a2c4c2e32bf511a622081ba872b0ae40608281088e01ec0158021004e006420e88ad072a11a423fc25503750e5645581f5296222e41a4834b069a52443578441036e076c20488b106ce0e548d591db078a477a15cc0c100f60a04015834900320d3c09e8897088a17ac15c441d915652c4010834900320d2c0448c5908fe162458c42b991560ae445e94b11172111c0158021004e0d2400c834d083a124445685a30112316423f83e10b13102c458441d91560084273834909de00641a580890abe521c46142b9a96222e414086e511d61fc441982b90e3d0306140807b09f200ac06081f30b1206dcaee81bb02fa09f4afd841d04aa2ec22c4c07b01820a04234c441080510769958c92880713e401586ed0d5619ec13e86d10d5e57ec12a932b0be10fc6371940c81830a04060812510c60fc447892eb060257c447a43f18dca051417a807f271503061408019005604f407882f506920d3c22285eb269a0302078c1e703da218a060c9231116262447a80d7279501ee27c84e700f6184c07889d7128623241f889b500560d2400c834f088a04f40f980c087e30bd41a5834f293e116c4af8e27139903064ea86e32bb6270417a80c1105e54944c740c1925627542d586e3095a0fc419b8349069a1f3c3a193f90ce611bc2348977240e46349de82a5133256c406090be87e30d2c1a786170d350cfe4a4854f12ad03c632183370b1201ec27c84e709ea13bc15c80f1118e0fc436e8e23105e100c45e845b116a12bc20e874328260cfa20ec5ab1185100e1f88e2310721fd436e9353112e576c45c848b097d03c603d85890572190c27c84e70c260d241a5834f08061b742f980f103de1074aed8445023e4aa4a33848b098647b48e987f10e5220cc0b486492a9a20ea20ec02b069200641a7841c81e301ec27c84e70c2600ac1a48019069e10742c48643080617cc03d84f909ce184c34680f103da576c1a6834f18b221d4441854f271d1a36010834900320d2c62c89890112222c04080fe81e3162432184030be61b7403d82b909f2139c30985ab06920d3c222811f28ce1a34078960d26dd1a3622d952912f9100e37f89d10b56262c447840303da4eb219fc66d067d190e2c4864311360bd44934643924e162444d85f30dba242c321891f08b6245c0a293e510721cb49e288668c87226c25d8463088e389c4c8458980f603f436e88ff113e24c4435893b03da54c220ec13d08890fc627c84e709ea13bc1a5834f0c2e186445a949f11450ae645788c705e6227a10ac34f088903c61a5834f0c2e1864b05407b80f603c410a88f102722714b1589cd13921b74b17834906960d3c4c1854f2bb6111423189b70bd6527c256866d187a18644a940f1842a00841a4801906960d3462c808908b61cec078889711be218c47a88e9083a2c642a7808111ca3c747778f0708160ee447140f18e76008400c808908b60ae462c86ff06920d2c1a795db0272190c34683f1088a1b142c485eb01e21f4c0f6888b10ea21ec44194c3290e123c43c47d386920d2c45588c3116222e458c854f290e102c61e848f2c311cee22d82b9042a1bfc1a4834f118e23e4447813903da03c422246ff8dbe1b744e840f1abb60fc41a5834d279e076c07885a70812267c2d5891281e3576c32186c50d1a17ac07884030b1230f498980d71246153c4854403911e035c49340f1abb6190c9e7816f0d8a) (ReplayFast.packedGroup 6 0x43b20e2c2db05b2240432e81ab0b6e241433781c5119607cc49086df05ce1a74421883d0ede1df432188fd04ca0aac186811f02de06da321c65d038a232c49086df035616dc482866f05ce1a74421889910ca07b416d82d9120254ec27a892485cf08142c3858d04ae033c48641c58b6e241433782db0cba06ac00f84e9040613c400b81c51006248404392fb21da190c2ad42db85b224041758898838b20c416c8901113219740d5801f0406005c16d81c511fa0bfc49286dd27de021c2a290ec838b22640f382d9120216dc48281c523ba190c49242db9132197400f801710ca021c03f8ec085b3080c16c82fd0cba007c27482e685b3081c10182db05b21b2c1ca46c58b6e241449282650cba081c2a895b52255197644c892110ca1bfc17181ab040e080c0f6807f0cba24045da82fd122a249430b81450dc6414a32ec5b7120a1cd447e801f002e021c432807f0dfe06ac1038203058209941808ebf0d8a3a1c32e82271d791cd637f889905fe24942db8905040e007c102801710ca021c49095b500fe154438fcead060a3af237fc5b7120a081c37f88fd056e0ad43088929064a1cd237fc5b7120a0c8419188cb2bf624a20d5c2070bd606ac91a82b711f906ae17181ab0bd6081c37f88fd057a0bfc17c811f0e3e240239ac13911951c7e44c8143124a16dc482801f09d213c4102801710ca021c03f81630e4e1dc496b93eb060a39ac113855b1d59058e0f6807f02c51bfe0d582a5051e1b164328207003e005c44c808700fe39b20d5c1ab11fa081c00f8203002e1b1414990d5044a021c75a46c590ca007c00b8899010e01fc73841ab8356232c2f5820702720af20d5c1ab0d43007c274820305cf13c400b82cb810e156c87641ab8bd61a3447e86a105ce24a4230891d0356125c486848d12320aee33c86a28357118448e81eb0bd61a342db890502e206ac398877d0e6a1dd447e85b7120a05c40c68029002e226409e82bb05c60bf4480814304ca4d1c165468d840e1b12173c18d0bd6081c01480170d1a2264173813d0d8b0bfc15b46438932118448e42e7831a17ac2db890505760bfc32142bb840e080c97b82bb120223f41738265024a3ef2346c5eb124a17cc47e8899124a1a3424c849b123a2434a61845b10ca242449089111bd22452346c92505ee079c36e85b7120a081c15b82bd05f2047c480841b09ea1cd22dbc207040a588c465868d062e074418c86c9067a080c2db892905fe044c48c8493003e005c04395b51d291a3610382052c46232c47e868d0d43049444c469b840e3f2c841468d840e0814b119323062e07440ed81dd0d1a24a446588fd064e044c48c84931fcd1a3600b925c8c8f43c484182251dc9190e46588fd064e081c0148017113204f409285f1ab8a3e82089c189022516de1038205264516c60fa81b489fb0be43c244f98da21b2cb01831a89eb18640a187290eea20cc0b392d70c8e13be08f93f489cf11540314473814a211a238cc0d1606124c60143f38c4a150a1a6c22d20690d2e46a896d091a25a21a4c8910106263218fc8cf126e123449a42219eb2464c0d18fe28227081c1028685063d022e24c86a0805706840894027804e3b541c59180804f0e241c38ee08043154c32a4019804e118400c88bd2c1a260c1a6888707e602040f693892789006600c802b0dce21d4a9c81f12746242a00cc02b004e008427384ef00321574995808b08e20884433855320563a5c17e821110dd088601586e7069a54e40f887f302ae088407b80d7113508860f88081276a4e32046c38b22a500ae0468957003200840458471011a13bc110834d069200ac7448211121500ae00c8021011613bc110802709f200ac32f890b05fe084413d89311d3639a41498e8686930064010808b08e202342778221004e0d2c2398665069213d477e8e8f044e39d21a4c0270cca0d247778e8d044e39ca27ac471004202342778221070e3a5c108892288e711c400c8021011613bc1a684e706920d2c7618ec5070e1574767447188e211cc455408d804e0bf4461834d0042139c1a484ef00320d2c4c4808d0aba021420e8ec288e7020c42f4471810a01fc43a441d9d8a0e1c767440387120e348ad439583a60cf21a7c40908290d36171802109ce13bc00c932b0aba0234815433fa70a20d216fc38d222d0ae63778784842b18a416f41418a9e1952086c24f27ad03c636886aa81d7473c7b683c1237103863fc919123060ee48d140c18dc611c203dceed1df60e1c78e402780f652c401389bf095a231c44781ed124e0cdc06b80c11392116c4c589b30102051407b87150e221ca4382816b02e60b8cafd88f8818312ecaff8027118e223c0f684c7004e223c03d87f302ae03044cb80e1016602dc47c82b908d2100a070c027111e249c06b88c703da03d2060c07b004e52c44df8349069a1a8c2d1867b07ce1abc4ba80b3019e184447c80fd06424fb2044c1252695009e1a5834f01c2527c01380c100f652c41a68c5901d6561c37284ab00420d2400c834b01120504b008b190fda07c4455898912fe16dc4a4897b0f76050c30c85a901b21c14239874281d70d2c1a780e1293e009c06086e500f61bb420a80f1021a05043f8883301d617ac355834b069a0d3c36886d32b09050670a8ee710bd0436376958c81e313f4273834b069a))) (q (q (ReplayFast.packedGroup 6 0x9408985870b4644040e2887711c2069c94841c584d606ac2d585872202095437384970912170c43040df81be0094103820502264c8c4b688ef12a20c84134893681bf0094103820502264c8c06f81c512e22554190893904d30be434641c58dce037c1358025040e08140899323035609a40e2886c84d3007c10180170692021cada826910e20c8481582f910d109a637381c50355037e103820311a223cc1a48bb50dce225447b88612bda239a012c74301be0094103820502264c8c4a288d102e209ac0d5886d12aa1b9c9d188eb1eca253415d894a804b037c1358207040a044c99181ab0406009443889712b7e084492b8233205900960d58207040614bc86a8265004a16ac00f801712721b1439d4025840e080c29790d504ca156c18583090356090c06f826b09560cdc012826104d21d8c3b081cf058a1b1a012c0df04d6044c0d580d7004a161c2d1887710c256dc4444025840606ac2ad80e3205a044c3448025040a095c877850f0eca165c404881124aa1d34a2c949521d20ba48734765840a095c0128017076e0342297c211035509ae0f881eb10c109a637286e7139e1b1449c40df8e8625442ad81ab040e0814089932312da0904477876f0ff2090c42d8689003e080c00b82550422435481690ef04d609a413287bb0a1e06ac10881f9046600d410687450e8e1bcc39f880b01be01642d7861f0b2233fc3b2852e8ff306ac10182111e951dbe08982050166095c2d18993016e22123a1c01f002e0d2439dc0872b6a1cd2346c113040e1a322adc207040a044c991801f002e156c4b688ef13861cec19089370d8a021c30989c72b6a1544756473b840608143a190ca8ab7081c1028113264606ac2ad897110e216ac37392e7259a1cec40a96070edd156e00f8017010e06ac274820309e208143098e851cd63a84108822704461c7c74f855b05fa1b143ea46138356081c274820309e2081430990270ab61b141a487d504224324132886900fe22723eac8d1064224b23b7c20504ae52e4089820309e20f441ed86af2a121dbc95f90268edf044c3448207040a3abc7358e9d1d563a9c7508f7f05164a9239dc01f0406081400b9045219e08940438ea88dff1b142ad468d8c220ada336c4af095a2692173c2e71e6d190e1df8eec8be300f4a144349840e080c346411383560d243b781131122274c2dfc1f109eb1b9c0e2d3a32a71044ea8483490ede080c2df888903e207144dc811312e217c4ada873509ea1a641928e9911e609543e845f1840e1b1445f893900fe0bc41918eb50e7609944aa41c583e206ac06b84ab040e13a410184f1091613d42ad86c5117e24e403f82f1038a3a2497b821112a9071649c88bf09e213a42ad81ab066e081c0148017257a0bf40b68955023e04f40a193c9038a05d44b844f58dc2081c10182050e6a40ac27a893906460c9c4b8962311e513d617186c505f2273c45f895509ea502a2dfd50906921dbc0d582030dfe1f5444085bf0e6a40ac32182f90d8a21b4446885d0422154467345bf891619b40d585ab0dc2081c01484e909e2081400b85450ab61b1442e864310d207bcaea88770b7e161c12b80b3019e218409e8173024a17c49d045bf8b7e4efa3eac3490ede542437f87d509d2080c2788e950ab61b143218b9e8fab126424a886110ee1f4e06787d08dff06ac2d586e10406035c0f893a327824ffc2e180b3252203d42c387192bfa207c37f45c38356035c2d5820504ae161c2e1881f0e324bfc45b88950fa307cc95c46a18b0e393a346c2fd25ed184e10182052196089482043498c26274c97581ab040e080ca8486a10e6a26341a485531d2e39fc75e821105162574ac889408c270aac309868d10e601fc454461388c2184a321c207040a21a4191832710e2588c4304613803e005c04381ab040e080cada86430c26222444685511cfe3a5c75e8211051621b4ac888688c8706ac1038203117e23142a88e7f1d2e3af4108828b1142564444e4613ab6a007c00b808725d613ec103802909d2080c27881ed0c860c043098bb50fa2517c191813d038a25841c1843f1d2a1a5c07f47d1927203f436f85511b6624ca321c2032b221f4c3e887d5167e3a54afe81a707ba190a3eac4e909ee08142d294b904ad1f460d5820311e623dc3e888d08fa706ac1038203040a07143e9871f0faa25541088e87060a3a123eac1ab0aa256fc4ac471f840e081438f47d38356080c4b88973128a1f462a8942e8edf221445d807f13961dbc3e989370d8a271c442801f002e270c36f8087117607b4ada87d08fa7081c1028323064e25b4b1188ee8fa3080c81582e30356081c2a892651d2e26a41088bb512a11dbe442801f0406005c3b787430f77021c7454743910a1dbc00f80170e86021c738476f80fe22ea3a1c1ab003e005c1088223044a2544043873b89d213c439a8ec105fa156a39ac20321d91b1610382ff0d890b2e00f84e9040613c400b953b05951bfe2a285c48d8b183415b46a18cca56d2346c083010a217232ed2df1e49190e10185b7a9e238cc71842ab803e080c00b82ab09d213c4230855a85cf089c7ae42dba34a41f4149912885b31bac99441c5840e0814b1141ab838a0b64480865d035616dc4828207225a099447e868d0d41071649081c512520b6448086110c121b1447e42ab810e) (ReplayFast.packedGroup 6 0x1b1e36f858d2829171637385c48d8b50fc92a880480e701cc58d46b1892a4b92351c6ed0eb51a6ea2683b30b021ab2346c20f261614dc098467d80b24a82336d083052a413a311c7752955187e0f986ed2b850026073802c80030004004812c8c37143c3cd87950e9a202ca4a95a905021a249514619a8e60dc2309c103084913c627885370a6a01dc01646038dae1b343334601892a57522e1c1ed01024be4953455b8a6e157229cc5392a59006600c937a8a5f0064a5f40f9803203e227fc0190c0513f600c959689f70064ab044f7803219f20c3c019030d05e600c817886970064311434980324e0a18fc0190fb50c2e00c8c38861300645dc430780321ac2174c01925b50b2e00c8600859300649624151803205420a9c01902a500b600c802c858f006427f42c58032193c2c18602855717f4135c4d9109509a6a3e948b0ce1090e03f8e8884834d949e041f99fae089c7cf41c5a04e538473541bf9e92089c7aa41ab8dbe4dc20aac6ef02a905d63719524829707bc9aa41478cf21aa200fc01f207104fe28a94ec827b0294174411387a6567a06fc03929fd00a6100813e804b12bc3bd401f845e438a00bc0250052007c00b80df2b261cea06fc113004a57ec01482cb0602023c3328734810f01fc0774029805206ac103820502264c8c43880d712e2021c4a28cff0ec61c6497f88a4810f0094103820502264c8c1018bb52b2625944b995ef114900a608980250dda07ccae1801f002e00a427e86c5010e56d409e80df10da22840e2895881bf06ac2d583370422037c440885d111a12b4339942c81bf06ac10885ab01ae20d43b1871901be4bfc462413d803e005c04381ab066e22244dc88bf12aa273c06b84ad02ea07b4a38830504d100a608980252bf60b8c37681f32b8606ac19b8207040600a409e88891372035c2568175028e25545da89ad117e05140f6807f26a1051e0d58207003e080c2788017029504f608980252bf61bb40f995c3005206ac103801f040613c400b813d110219cc0a3886d029709941089029054a437495e90db0466021c7434147804a044c37681f32b86220425681ab0b5657ec1718337040e080c5da959310fa223430b86e30aa2308209ec025022607ccafd86ed2b8600a49d4813d0c6e56d4180801f002e021c0e2820704062ed433686e3035616ac19b88b711661544339861724b104f601281130dda07ccae1813d028e07b446280252b2622820a3c02502261bb40f995c3027a007c10280170296564c0a3808711420a2c182807f1cd5052e0d580d7066e081c10189bd12b212b40ba8bb5136223140a293b125fd051e01281130dda07ccae1813d0356035cafd82e3040e007c00b9593010e228403f80f71cda1c54151872902d104f600c81ab01ae13ec27884e909ee54cc08980252bf60b8c132813d04ca06ac19b820703f2080c102821119fe350c864902921b21d7c3b1824304820c1c1058209068a1dd40e782c90296051c30f861b254104f60d580d702260094afd82e3037e084467f94c9058d037e3ae81aa805306ac43480d71272044c01295fb05c60b14184892c804b0aac13580df004a081c27892eb027a00a446792bd28bd09ae101826b2a1243b2135c207040a044c99180df11aa009409e8029119e517c975950910c223cc32f8895038a23da09ec0df10c2081c10281132646235401281ab04065644a8488d104d6225206fc025040e081408993230356080c06f887111120c2ca848735064221a4ac886c510da223410885512ba64342014c029002e04f2185c0df0226081c01484f1002e0c2c18f886910ba04f40928fbf1f420a4c95f869a863f13a427886fe8617037c103820502264c8c43884e909e20c8437f886881bf037c155c2ab00490aee37592ba81bf06ac06b802525d60b8c06f82bb064224e416287d5061333fc3af87750356084400f8017010e2274134830529550b1649c801f002e0d24043889d2b6a03f40e2c07f03890aee0898207040a4c8c06f802525d60b8c0f481ab01ae00a41018017125e25c415d8945176a0d244b2813d114a25cc30b814528be049437185eb26dd0aee0898207040a4c8c4b8802525d60b8c0d5821119fe1d7c3ba93fb08b6259206fc02525d60b8c0f481ab01ae081c102811326460cdc00f8203002e5644362808701be25144b988a50c32084403f8143059a31c43bc8719039e065407740df803e005c01280870d8a56440f481ab040e080c0b880df12b22314135c21100fe09a41828e8681bf007c00b8025010e1b14ac880df114201fc4aa95b5038b154438f40df8d8a037c18281c484d306ac1018205042201fc74241c5803e005c04381ab0406081430982111d09037e00f8017010e06ac103820301be0844ada88bf0aa2436a06fc1ab01ae0cdc103947100fe31da012c207040a044c99181ab066e080c2ad802501be07144b688ef110a0c1c18281e90642084406b89371a861b144e39471117507160e2826b0956037c012855b040e0814089932303560cdc4b888f311120c1c182832101ae24e436289cf28e222fa0e2c025040e08140899323035616ac0e28257016609a43eb887110c20c8439e855110d21b144464269840a095ca5c80df004a081c089932303561a8c357867906961844304831f064221843ae88f6838b1b9c0d585ab04d6)) (q (ReplayFast.packedGroup 6 0x6642228cbd04a6042409680410c72059c6cf8d790b9a207437e8cb11b360f746c94167825a01040f0800d0db232f416e821f021a0edc0b38d851aca0b0c0ce928d0a2a34fa0cec101096e12d43c9876704de1724986842e82cf32f408683b7096e12d4288927b0f2e20040b380fb085e13b42e484e50af5059e08683b702ce49ec3cd8725008204bc0d28d7a82cf49ec3c9876702020bba096c1e1001a1b6465e82dd043e04341db8ce31a12338466d851105120b0c096924919ad04b62e684b7096a1e4c3cb876710021bd42fd80fb0c6e520c217410984a600340cc8445197a055408683b7033a04b46718d0919c214442e68289251a1e5c40081090bf904b665e800d025a31ec6cf8d79071214443ea412d997a04b415082871b0904b665e810d076e12cc25b84b5025a03ec080842f18f236142e4838902c2144493d93390f2e0634400944b00b904b608683b702ce04b43b382ef194216b402c82008b5b3284716838902c24c5a096c10d076e1c743c9812d24f615960b08ca082cf04341db8c791b0a05840b342018ece0d0c08683b7096a12e410086f3012654bc2b282ef8b9a0bbc6a94565994237f41c4816124de1d0a177c51124f6059c3cb82ef283d094e0f0800d0db206642228cbd05ba05541a184b5097236346758dd71afa0a8410081010b9a15942d68c8100b20584096871d0e461bcc4148093109e3754a978dc1012e027465c82531ad516b60068d8d043e352c1118d1c8acb33ac01f8d1c833b0674020803718d106766758033190105560aa81998cb631920aad5a71b7a00346c7810d076e37b42888155088a33bc65e927b054235fc3c98797020217343b3880102ce354c17785fa82ab1444ad3810d076e10d46f0815503324a343cb880121f61a5c6d24199ab4e00dc0478c8482ab00346c7829b1b4903b625984b500f32a7c550848b154d01a60aa819c80bf4b841da400d811e017c1078199029a03b4346810d0daa1b3c25a8079087e10c4006838b00d20f541ed83df0d52383c7008def1c1a119c3498c0680d3075c0ee81b50b590036034810d1942324428285cb0aca318c64683d9079a32740068c888b5b1b5436786148acb04341ed8c8c80f3017c1078199029a03b4346877f0f1e141c2b28ca100f2047c3ea8445197a31e203cc05f0d1a06640a6820f01da1dfc3c78565194204341db850706a61e5c4008079086a31bc648958318f9159608683b70332053428383530f2e200402f868d096612dc3ed807908c618dc1198d3f0b5a15942fa47db829a047c2228cbd0fb608cc68946158d5618523edc11f029a017c10780ed021a0edc28383530f2600dc02c83430daa1b3c0eb81dd096a12e410081010de6024c3ea87db1bfa54bc35481b70c291f6e04e80971aee093c66947d5821a0edc1a9879710021e6c39282950b9a1f742fe818d0d1218523c7c19919023474119814c8eff0e2c1c38c808d1b083c36a86cf0d1a4d74098405f896612dc02f865f08c51dee0d18a5e8ecb119c6f7440d821a0edc34c92332b521032331c041025e4bcc1aa4615896612d42388663091a122c58445638076402a209c3a300165682206cdc10eae35aa1a0c5cb0b9a1034696405f80be066625984b70cca118a02fc14d0332089c0a6819900be104c2b180790ef601a469f85650b5a34741a0810d076e093c12a8d11260e34ea2d6c5c90b96185469645658d2e34622b1cd1d1a7e04341db811f088a0c6c65e879b1a261c942b287dc882704341ed8d2880bf075c0ee8413095232a402f81a3023e06d469f810d0daa1b3c25a8d2908620f641e687db0d5234ec3498b288953089c0a64413829a089c69f8d1d1952017c08f881d088a103665e8d12875f28144fe848b13fd0c6e28380412519059e93d804124dd055634986971b6d043608686d50d9e1ab425a84b908ee1aac2b184b302aa1104219840d19ee36ac6f787651c01055608686d50d9e1ab40eb81dd2b81043608685630966075c0ee84b50f761e3c0db811f0b5a07bc0a2815502ce1ca43f892891849055625a8563021a1eec36782e30f0904362b186d50966075c0ee815517c20c6c3ea810d03710c6e36a86cf03ba506c97e41558966158c5b0830302aa12cc2b1877f173612d461184b91832078436c84131c02119c6f784bd075a0ebc10784f3004609f43fc8d8082ab12cc2b1877f173612d461184b9096e307436a84a9197a0c6c5f0867306662d842098c290b561fec6c08c2b04ca05545e547fb8c2e1b8cb1a431b8daa077418d477f83ae07743bf8ba50fa91fe617094b48fb734942338d2c8faf04e4ace45ad8b5a2aaa3eac563096612d43dd8c2d1846124c58847bb8ede2c5c2458b0e8edf123424c8c268e6b1cd45d046398c7236141488d3e8ecb0694a2a45638eca158c3dd47658ac612cc25c83c1077210343b78dc504ce330a2b1c4b50972158c3b283ac8f7712cc25c840d1bdd1c7e38f8bb68ef714142848d3e8edf38341df8dee8ecb138c25a84b925a20ebcad287651baa0f2c65c4765878a0f1c66844f98dc24e321cac2f909f246b416e86c907291d6e37783952b591d0e02083b906a915c62b8961f017d1cee2e6850b0d2a15a42fe882324a21d9ca46442d8542058421646fd8a220f1434986fd06b51cd6a3b8b9b091e2eba38fcae909262eba37fc2a91f79) (ReplayFast.packedGroup 6 0x50041be483d868a4fda238c38b1cf106162388185161212346034187830e120241cd07d1dbe08cc8d040b183b202c40a8427f8626046413f47ff81c61ffa418cecd22da08cc83547fb8ff62d4a413c0411e5118be3178542904b542c8b041bf837e3cd240ec51f286920168188e7685cf0b9c7a543e587ca0d8a216c03308591fee1088bbe88af003422b81668ff30df41bf84e128b51f765f685f317dd1f6e03b81788d030ba412982bc8b271a042c9829f202d1f5600e83fd01d11f2e31682e08f7b09a495e47bb80260d9a325c6e30c951e3e37286dd18a51456288851529b2431a0a4c1490932122c5934135826a00b23bfd39507c51deea1c84448edb0ba49e34739824a1ce23b2c1ef267d114637784508eaf1bbc99847438a7208623a0c62d03251cbe838904d052a3e7a389c7131c760e347ba47139ec63db41c58e388c5718ac31782c68dfb3cc4717838d1e5918c63188ff51cc60e247ff46318c620e341c38e588c63395c1c58fec8c5b18c431682c68b0316040c946b58d6a38220b6cfc102da0e343de464f9eba193c7ab46f59f86376477883871dfd0b7e84286f505be3a9237ac38707123ab236ccedb0db2465236dc34b0ccd19ce013867322ed1b661c591868dab150c16446cf86820b1a354c1db0d1b07540db468b8da21b2433346818b263ea2339d189071a3b5a336d15105523f32327c38d1c6d18f628f83d9286913de27b919883af0d2c0eb4639a08241f483b904f20f612d49298a668c2b00cc295445788ae0dfa2fdd07f071a39c22fac2a12105178e088802c8bc317847a285031e851786284850f1f2917662cc874a8b5b069434c8aee8b3300e4391870d256115ae2b5871c8b270a7415090b28af71a6434b922089ef0aa47f143b588fa16041da447b88f6589226fc6990b29121e21e82be890b15a49274475a16242b434c9078882713dc2424315862a09321cac67903150c3e93385c70ba90c362858567068a119c2e5874109be1ecc3e4841284e73cd483581a31f3d061624c848b160106060c28181005906b60f7808527c5048eb08866d1f4104861d58681090e102202dc273072900a633981eb2a1a1fb43ec8813068a05cc23a87ef258e1df43f8877506661b940d6872f061e0c34a6393c3012e048c090802928423e1c3e6805b0eda4fac38945758a2e545a2b2c515249114e6038806d02cd14ce0ed92cf247616cc203452d8072068c93b44b98a224cf225bc2951aa512d61dc9616896719ec35544a98156059a228c6291745103606c85a927590f7e15493b280e7059c0bc8366801b003403943d3801a14e2162c00d05890d9e006925c868300342ba4309801a1662183c00d15690bbe006952a813f003404f42e9801a1762161c00d292509be006911284d300342994253801a178a10fc00d24b5080600693d883c700341844067801a019a0f0c00d26150776006830683af0034174419d801a193a0c9c00d0db5059e00681e282ab3c1477483c71c79045e00685e1022d053600681af24b904c69f087ba825b13b4272855c821b14b439f4109801656aa034c1010cc5011e00893a4801b381425980470db2003436780690cce317a034c04700d20534115813080d312cc25b8463008e003436786d90cce04c468a84a9008f04340eb81dd096a011c21f816700d20f7c1e983d9036a04240aa812d1bde330c233877a82ab011c086806907b2023c6464109808e10fc086810900d104b6023810d00d20f6400681611b2501a60478047087e0034096806903263272034c167001a011c21e843f011e04b40ce8069021a055410081e108a233ca100c1670b9612cc02384b7011e118c31b8c890eae1a2c63a826918c50786006810d02c236441e68d92833b367c2b28d088327341c0b08d9a825b011c21e86cf0daa1aa40eb843f021a12cc0ee84b500ba06d41ed8193025a1a4c7064193808e04340ee843f03ae12cc25a805d036a0f541ed81670eca2b020b3c047087e00340478431087a569c36a86cf096e12e46f08cfb1b2a32440b0816703261aa455b8abb06ce2a9a0c9c047086204341ec8e0082cf011c21f843119f600346ca808f1922058421e8e1b03ae043425981dd096a1a24349805d1c320f7c0da4155808e10f436786d50b0e1aa421f95a7001a12dc25a84b908ce30ec6038c4106ce363c6f68cef0542172c2c987cb109d01a6023843d00d104b6023810d07b610f4707410987b233da076d2550f8618f2023c109088203b46eb8d83021204b40238167001a03b421a8dc91b1a11046eb8d1d053e172c25984b708c618dc28985fb10461d9c0aa844d031a209440588290fce04341db84b5097212942338dc10eae35acad48dd51bf254ba0b3c4b3021212dc2318637088203b46eb84351b92172c08682811a3a144c2fd882b104a1d344058da32af2103465c8dd507ba37120aacd8d03c21b6416e8d7d043e064c389412d81da32040068d8d045e3472076c08f02ce04b4084844102aa04341db84b3096e118c31b8d3f068231bc2888389006e209c941879705e2200407686890be9059e08683b7025a04242208223045e059c0ccc29f0f49059e65093191ac904b60848441001a367c0968d15054a3622096c109088200346cf8511086a36540aa810d076e023c63d8389104e1e5c40090fb0d2e3622084c00d021a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251446a88df871a250a189c1670626237a4adc15105c11b5635586d30da925660d08f8e92af3d5c7b895831ed1255609f85130a12475a4a9c3b707820f1c1d8917892a32bec58a8a5d162627ec0608af2929f16842ce840b0c5a22fc170488d911a4b0a4a0c2db110a25347a88155928205524a6c28b054a3afc11991469297221466e9495041a1424075470b8ce61c4c32680ff05be337438595788fab43f474a4307802e167c25986ab0da21b4c33a82c9060e10dc46f854300461f5237ec1a5034e1bf249ac93511a925268c7912b2302525c83f49479dbe45fc1c691a0928b3c5c75d8edf1d561da47824943a26a44448e48769236d250611983c701d524ee34b81a716662b745028b350eba2bda49cc3c1078e45e249bc5510b8124d68e78f8f077a480a499c551256d24c60bf8480869f0f3c1a7492fa1223bcc11290f8925b06ec7c88cb484133a5487682090d2e249a16dc87705b524ae10d874304fe0782494c5ab2375249e74190c5045a40f2413ce83051e39b2305c3370c15198e05b80f284172a0450d8b97173a07b42a886e324c9082615290ff0412082ca7e83530f361c3c7a783ed21a6089c88d43558f120cc2194c1a10651042641383550f361c940848f291e7e51bc7a0410986aa1e6c38789270342042433149279f360fb47d645d5857a11142ea877a924b0c1489b489794b22bac5668adf112e27da491c03d1e7922a6454914090ef21dc860828b22891b5e36886d70c55248608a827a923f41f47d081a31e6d22ae2a891ca89ef13dc45590b3054e3ea248ece31046a3d0a48dc21b03c219ec1cac21b04321d0c0f0801b003a0e5248cd2f11de20f2c71c4917845e08d485e40ff81fe47c48d9838b23ad24560ed83168953110435740a7814e12a2275c111060d10b632085050859107637a871307960f24aec440386fa0dfc275949a811b0234201841c92273d1c9c38f708fb748f40dc92370fb503a600e80e9022924461e88472921f47bc8ba869722dd21be188886e921b0f442be92b292170f24776487590ea38d2046d159011a3b0a484c0a9076502c60ef80b0920f3d6c7ab9183079645fa453c133035e003401642e585ca229a482c037008639ba481d1591d8608cc8304901a902501247fc6050c1e0b1a47ec09f01a123ee76982a91ca50c6615b9469057d01d603a8318831700740c5486f8b061a1a162c1e110dd081610282c491f338d47aa82331e6923de17582f7178d23d699686a291e72a341768aa48317006c0c58538845308bc11490368bff2a8c2a88aa48aff0f6c20b419d8afe160c0ce45f980fe07b4b07413b8bfe134c2fc4135827604d2478d1631d9208cc83348ef854a4522476cfb5044a394a474d0e520e1239e2498a4891cb22bc55282f314fd238e2a98ece91c33b343498ed08cdb19b482f48df822a09f2412d407037a563a172c8af05e60b923c5c82522a90ca62cc878b0651235e5da846291ab473c3d290bc919323241c148c7a24e0a447f148ab854a531227bc4f720f116462c888c711551d4e8e093872159192eade85510ea620dc32548d382f206e2468c5ab0b522b52091d45f0245233e444907e919b232c7b581a51e59232e0d381a11fe501a679b904f1f4241cc034907c91934bb41e947418d4e1a943a048c7878e3dda462c5a32a31230e3718db2914f229c07e48bf84fa3dec18348b3834a22ca45ec20305aa01ca453c2f7114d22ee7eb906d05224482034c1a300d10eb62be83ac8b8f171c9334115823204540b348b981fa15542a88b8e9123412c44848b78afa0eca172c2e5152122d607e8551173922ce34c84a490d31bb443448b18c1256522c0cf7b05d115f62be858082d304940b448ada3f60ef47c448ab9ece0f048da44ff89fe180a454c28f054a415244cd1c3113247da3c0c78116a1229e1768a7c914b1384a3648a38aba52f2450c3f528ae356a44fc6e90d5522760ea84089137464c7c181a1202122661de8f84912f07b4adf455d89d6138c2ae48278f4a00f441345998342166237dc0950df522562a985551661224e18f840691232fb42a88bea911f0874559488da5da0782445c4f32855026e19b809a91132224151828b1f91222689582911fd1221e8288fa3051a41ca442c885110e422c1e08f38910f0ee41de8f40910b3cec84383c72145052625d81488e770a3c39d476f8a1e56a233fc4970edd09d633f82748f1f1b8c3c741218b6604822a5c5df0a9512ce37684b28eb70bf43ad427f8bce09fa441c53f0325003e1a2800e91031b7c9dd487f806e2ef243ec6e327e121ee371934e81171b84045402b807e00aa43cc2a3054a3f6a2eac1970ba9164e2c994108e73079c39c4877854a0a3c82c42dd85ba4e7c0a84591a3ea3e0c1de91c08693522c2c84319a73e0d2213ac275063121d676183c91da105561e081548c8b1b742f986448ef71dec15e48738dc23f842614029891a00a2315c62b032521c63268631054619ca437c539258521b6231886b886a527a434c6790325219e73893871da92196432822f045240b2432ce7104463a2a42fc85f10c7218483f822f1dc1218611882351ce1217e8a6905f04663b0242ece551f6e08947d0485b9d1a088c7394859a1be3b0a319c4630c664e5242bcf6f041921560f0821a9087313c421484b976a0874a4f4843843a) (ReplayFast.packedGroup 6 0xbf419d833904aa03c413b858a851f089c7264277a48a1d0c10d82190a76076c45281e10036101c1da83e284130a347d441bda32a3b6c1199078835b01cc3328209082a01cc17e8417079e05541db82ff067203c4047801704a2095417190ed0cbe11740de87d1282e197413b811f086a0d94147895d2a9606b45be8a21150a2e9c0f6908e835b2a0c6a681ad0dc22eea147c877049316dc4b6803d051d06f60398255011e082419c82ff05fa105420b83cf02aa43b422e865f0c6e0e540de84452482011c1244395882a105c1e7815504aa0e54091954b0faa225a1cac45d082a105c1e781550b420edc31b801704a2095421a80470492006418f83f307fa0d9c017839512ba552c2db81a7112d0e5643b828f8b6e25bc4a6828f100a415c2b8903e849313b42e483830e26193407f89750ac5085e28b855a841301cc078808f04a2095417f82fd0cca105420b83cf02aa0edc4b985870cbe08246088a3d16be24a46064155843a086429d806d081101ce12a808f00e6085c0aa85610b420ce419d858b002e491410d82190e8613b429f81e1003601c40368893076a1dfa10bc2f90ac20c040aa807301e2095410b93c706761db42c083e307fe1ef210bc155076e01cc078808f042e1d0458c42178b160b3c10e88a926f22e2c3a9415580e603c404788a5264a055417c821682ab03c444593c7114a4c94039808f04aa0ce40aa87d11f2224b40dc817b2b7216441fc839482ab222c9e388a5042e162c167821d258622a49bc8b1900360554adc8248842f086c2c5406990ce01a43d28233230101ce0398417079e16742d08017082a0cec10b860700320c7c23184330dae0ddcac2427595e22b4458389f90eba2c1210bc56100e60ce42cd8415082e0f3c2d080f1011e005c128825508c6085c00c831f06ee18bc20481db0e85085e2b094cf076e0a042768275085610a410d877b055a176c4ae805d042e16dc042893b034e225479245db830a19ea2cdc2f900e5085ea9385fb129241cc0acc2331da901ce078801704a2095420b85a10b3a0f3c19c833b082a1584180862d00e616d423183770a864de420482cf042e24544464073802e16742d0862d00320564a0b923d246e04dc039837988c610d41bc845882b305642ed859b0f7905660ac842908c505662228463008e4b0c0ac42e1808e0e0a0accbb502b20fec12940b1886a0c3c02880b105c11ba624c8a548cf720e449a89450466428c82490590ed242d2072c78f0dc21b9c62b400981ca002232ec7db026e06ea1cac7350729166e1a094fb032503c60788461011e1974078859b0b3f19942c5459b84aa197400b859b0b3e03c41a586e90c12168c2c3845d00c61e4436982ff05fa19ec10c806d080d100687382251da903c620086a70d4a005c2cd88ff03c203c404787ba8f7b2acc23147bb8f7a162a200c0f1167e095404780f106720cec20082f91e02533c3dd440188020c023ddc91b0b15100619d825501e2166c2d1859f002e161c316867b08c6005c2cf859b0c5a0cec07884008e8308742c544018b4640ec4b088692b160ddc07295b9080119ee81d84b30d5621a433a951d0b220fe45cd8a1b173a2e54275c1f12bd50fe627b8cb5115105565718752822f087443594ea81e303c430286110b36168c2cf801706021d0418f841081e3168c04782551e02055432e84cb0992116c35586d30cf619e433a80f10822045c22284eb0cba09540478f0102aa132c264845b0d561b4c33c86750b4603c42088117088a0c044b0868904a222d446183f90f7656e2461c2e311be0b6c4a08891118625e44ba821d12ab069c2db48c393f62c345898a5d11862c5246fc0fd0eb2082eaa5820a822f10d408b842f07fa03ec32686730e2618c44aa81068bf71e942fd475991be252c3a487891002221418386d5034e0f041e3832f22620c1488646d592ae0ee47bc95831f0103c632e84c90d5619e422d8759055a10d412a94cf05021b4c4b080f10996055478085a30d12023c128841105f2246c2a183f50daa2544448895d0b6e069c4bcc9492a4d1b564a587490f121b5246fc9471272193a36ace9521da51ac2db4307926a237c4a2415582aa3c042d1825506720cec32e845b0d56258418383010cf222d436a88bd97da2fac5188a9b17ca224446148b5802e06ec91e9237026e500410b80728dab0c042d1841101e2023c12a86cd1282048c1fa83f92b72011c36a801311791b3653f8a1911722b8405b807f1c8919762d18416872b0b6c45a88d4849322144a080fd276603ac11985511dda52845d941559e02023c12a824906720cec17c85a3299e03c41ca86d5082219741fa85b71d2a055444242498b4609440cb932325fa19ec12482ad03b656e43558759088a1b34264845527b91d663ac82bc81e31b2c0784977a65e11da317c3770c5d14be0f0852e92eb03fc152864c92e72ce453f8b8f14322dec4b8c1ed2c4d25be876894d124d25b64af892f051e25a2454c8a9296525ae15182a51ff125a675b90d7044a41423fdce8d044e3bba32ec5610ff6550c4488e968c97422487982251dd509662a8864b1ae63ab412c865c92cf4ecc7ab4965844a3a8a2fbc5130bee08324b1d1cd237a44e43b4911492c3005c2cf82c90d55257e83991250526461213bc2772482179c9eb46d5802e167c36a495d928e)) (q (ReplayFast.packedGroup 6 0x431a124c80710f50886110824915c51b3e2aa8551181108260d184a6821f043c82a820920f109261248491175d1b363748a4c8d371b8426346439de2190c7744681878a0eec80343538a0e0d4a1a6c34d1cf518d634086350d9d1a46370924a8d1b3e3c72182331e8119fe25584af096230ca124c22115d104c6124813116222cbc2478b248cf7086c29d92ed1105077609981dc8cdb3fa41198fa08cbb08c48e1464f91e2193c78882311cf1193e11a822f215d160648b8f1d046239f227dc4fb0b020a6c14b90c08c73175412992348a5f181435286a70a5d18be78790ad0466485a186c3bf061918b617a876485df511c17742498cfe092230cc6e725e9181e03682188bc716d431740e5897603921d8c3cf07610ed605683b4840f081c2f145fb868618620a6c1d1029917d6052869a89fb147427e45db8ae2113491a45d58ae2377491a45c19c7e08cc7c2459b819e533a26dc01309b509ee09b81330059082e105889a80a3033402842798dd61aaa08cc27b04f2046497e4581a0fa0a7c8d245718ae213b42c085f51f41160614d82991f6515c6336853f90f241c41538f9e8a731b2c36b45338a6652dc14d829f20f1125e24b95de8a6752dc477906689f73d7c8a544ed853a0a5c14f8fea88f71b8c2de4249a91e0922215ce3f009e3c32214c51f0b464aac0dd43ff8716478a1f9cfe720fa0aa48d2422195c6122424b8ae68417082c110437da0765302194c34f082d0c5e7ee82a923090c1e284810685df005ca4084fa85c325d433942db870e3ae213fc44508b60c3a13acff120260e3472e42598362229a124cc2d0922312a105c1a5034e3cba0bdc6a50d4e0bba0b6c4070a661a32087c8c705460a2c7e240f18d7a4402075c5ab167502c601b80411c95026e44588a50a3a55fca60840880e7250c34b896280df030c034c0c90059015e0259405089a043c18b40318b0e0b8c12a8251011e03c40398f0100d2118422d80570502533c19c833b05f201bc1db859d167e530c1e78031013602c42f5844108660abc18386fd04ea2254324882f106e4b3440385c1163a2bd456c9541140102c614085d5086a0ab418380b10b6e24ec4b187a5218902c64aa889481370a04922892b0e260b7c32687a50136110431888cb06522254492409b8e260a042ea80ff086a24ec18340318ce6193c4a385fb00c653ec1be837f05863b54276853d003a003413f803108f610ba037c05705f20cec12a807308b61184128808f01e23c0403488a51116086c31a83412b2a16948768b3f299e0a0422d84610baa10d4156806f293a1c4c07f893b1d2901be183806f12aa2542037c88512961d643a486971002258c1e386d480af01cc22d846104a2023c0788f0100d20954171830100ae063466381f5037606e421a844102f60cec59f809b076e530c037870a8137222cadc892d013602c407e88b9060e237c10580eb0d2e0f1c7cb40b192ea0b6c10e8248813719cc327894712a622441f1405780e61184180845b04a2023c0788f0100d2005c12a83390676026c1db85a10b3a2cfca61862d00ae02c403787130c9a25d438587a51172069c8e7406f86fa210c1618c4f06fe13b40378312816319cc10e80b081370ce403984610602116c128808f01e23c0403482550b0e0b8c452888b278e0b8404d80fd1172082c59f841102da1c4c7c78f6d07ea0ee47be416d82da185c12c954b25de3a5212cd2c300c6007402385390c6211140d0842f15d6296423c808504b1026e4ba838306fa011c04d84f685c319cc13bc21d21d902c622d8461002e537c33984c9079e102ca7d80b106fe1db4023844484eb29945018b31166a2b6c0f686df2a61026e19d833904ee026a0b6cae5016e287a04dc97507fa0fec04d810985a20b4c189962502cd026e0b68bb505c101a60348b3f00e501a6039845b08c201a4078808f002e09542c384c90996026ca678cc7246e48f40dd8133040206e4180844102f610a4084840b129e0ffc45f820f06460b6c5a78bdd145e1a446a04109a46e48f4100888b2b7224b4084832312822f62084c94117dd026e03984c908c201a4078808f04a2095404d851d088210cc02b828105f209d446693b302120edca1b88848137116c23083f3076e0f3c205809b08520be42ea8435055a0ffc13a867b034e1a5c48943ff87fe304a214c0fd172629fc50c8b8911721b746d9409b835a0ffc19389f911b223745688afd14b62c1457f88d101350ffe51e8aa717f217e460843f997020fe457c8b0887f30c9c1908bde87e7229445e83f305f2086c2db8e95078e24ec49743f38d9a06b413b85b71d2a0f1c0d3892f0be62c221cacf25044a440a0d6cc13064e2c1a0acc233044e3a6a09fc4610ac101a60398b3f1e0201cc12a813f08821474047883909921184078805705020abc0d68159076e01a20acc891286e24e44b394f680af4f1c445840b0b0100c601890e7220a44948bc917d00ae1bea09fc08f00e620e4230825104aa0e5414081ad02b217fc82090731ce23cdc04a813f078e01fc43f4395811e01cc41c845b08c2094412a830107e643b4167895f1ea2048c1e38435117a0f3c1f183950c710fce45c81ac87c725248ce439584663b5476c8eb5292e3b720acd3b302b109de10d82cf2586011c09141ada0fe4ecc8c0407380e619940478073035a) (ReplayFast.packedGroup 6 0x10f4219894d0f96150c48d818b05aa252c780808f002e0edc846805104ae031c486802d01f60d4c45c88c707c6121412981a512523bba242c48520450d4e23c88710e2617fc092866d06a60a2c4464353910e0d4c3c9879524aa202c4968fa71f5a12d47cd47cb8de207dc576840b067a547c2d193ab292218444a6845b0d5a19dc5d88f0108c2005c03187ca929b11245e781089297029c12647cb8c1e23fc18087cb189e150a4a4c33d0cbe1aba4a3c1ed272525060f781e716210f5ea69854f07ad16963bd85a480d307d498a93a700d206ea201c3f5080524ee1d384088b2f0a9c1e486950b2d24e6182828b0a1e1a642b4832f0f0e1e249288749048e000c106466d8cda023c72a466d9f4219b41178f011f99217628d951685070a0c7f48fa110ba08cc72a485d9fc618f47d082831fd200c41188fcc8507145c14180311f9a3e842ad82231f6d0a0e047851f0ab62172095c29705060a647ce40df83460aa4392870f01be01fc0954935868a430a2e4c04d07b623f2266c40b0999158e2e4856283f307e47da492da03a3434802492994b201fc4fb4925812a0fba0aed543010602144f2409982be057494b405580aa026437949218d26464a48bd1a1245a1a549154915922a06940d18f5c922b25648d046fd82061bf22e6c5cd25b9244e79086991e4d17f60d281a11f25165e2fe84d90b2d243e7fb89f891eb1a5c81045fd8a1617f499a883e91e349443b388f0890b3f248048fbb060a1212478c5cd29190d2628583490bf904361a1810c91df0b543a148d591aa3ea40198e7891cf49fc3af48b5902a214e966877110a5179e2d5826085f70bec10a42c9858e0b241a086ac8a5f2004426436b86d60f2c1a29217070247aa1b5cf4306d610fc7984399800a08321b5c43d1f2e1fdc1b584311f190dae3a488010552172c4278f8e868b179c28781fb0a5e0f0c1dd83bf0ace0d141db91cf1f1e013421f8431087a427480f9223245a00fc3fb844f0b961d141cc873f0f861bcc2118053088e0dac3dd91ea8bcf14bc1df90bc84e30a9c08085cd04e114be2978f7d0796480a297c52f23720f14901452f876e14bc80490a5087247fc90184432416179c7839303289204e403245e7806a463c947941d2b0514be85283b7281e482c218920323fe1a4c22784910e01113eab2927084f7005c13d4203840614ba0a6c1db0299051e3758146884f533c45a42598096096204dd5b301350c4e2f38312883305fc00b939126d60e9c2028c110da624c40c18c090dc2106421388df14722ffc20481f106ca113c55148df83aa032c00441c7838e3d9246ec6e30dbe304a238d0af08e2425246cc60d08a1171607b88210b89235601a803f1cb9234e50f937d142d23467d9808f1cce08bc1198fdb1e024092362c467077e1b12467cbff17ca163460048cd8a12495440485532525232e1fa9460918f450c46a41498292544a461d2eb082d22f624c88e6914f093c5c1824c87f7243c8a8914b0d26453a1f7c03d07dd094e0d28041025e4bcc946417b8a3a05ea102c0cf07d106760ce820507f6541a0c0c9652199045600b811504fa04240c0939a8213094c084489b85164e1a417c56925364a2a365c2b508860ada13dc18125f9078636886cb03c220ba09bc01703e604dc13d80c311a5225e2308b1091071b94041936080e301c486e905d0446089c8918f01228d11be1d8801b08dd01c6038914720ba023c1198ebe80e34dd4038853704363c04ad6856080cb011c0328011029a06c4033487988d222523b5c47f2a310dee1bd843d0d5d05b60b692c08853023c748437b84ce10a218bc96b062d05e643c81bb0ed6220c00b840b08fe21e426586eb112a4aeca4880c9036e1ab42fa81db02f219dc204837b11fd225623f86ae8d03146c2ad45e58bca1a047f983bf1fdd22361198e50910b12bc2568c1a910721e43b59417082121fe2d4952888ff21e423f487baa064a3243cd5fb10ef10fc01884a890df16a42d58b668213042449044f98dc2184c27c486b828a01fc17b939890d31fcc0e4935e8c2707249e645c381ae16ac2e1456f8ad2091a0ebc51703ae4c92237c5352b910e962b7846f0c26494c1d248678e6a105a1bec37d108710f401848319612123c57d437d904e0df231acf17009e390a1bec735002e00c43bd841705f20bfc378954706fa0af400a845b11ea229431a482f85ae086a413c43f006120162a98c568ff310fc1f347db802e09ea24dc5ab2a51123e24d848f16010f5e35f83d68fab146c1b147bbab5e0d8a3c7c78f21520a9c7d3478f854a0a8c8064317862e41ca3bfc26700611dee28f80308edb3c5490f838b23cd1da622d87f8861b07ec294830c8ecb42f41c59098861f111422a830e8327094c43781928eb307fc186458397262e3c2c68b8487a70f4c1c1447d846208bc7774315815a11f4b1240ab815658942c183148ea708cc7744735806216742d195148e272254583855116091c2e2a786488a2b14548ec46fda94649c237dc2332439160632d85608a731604418447d88fa0eca22cc53908b104662ef81188b2f142c2cb928524f51ba63aa8f0c8daf209c14582a51d7d1b3e3678c0a81ff0234326829f01fd11e6444905b119d046e272943080bf046c056847900bd1b562b0902a8a07140c861850b2189140e28485050a06))) (q (q (ReplayFast.packedGroup 6 0x33f42ec8d0480b3051c09080950f9612b42558cb71ba6372c349806b1b7e01643a287e109420634488826b19d101660908cb7028e1f2c04a8dd31b9601ac6df8693095a12ac03384a1031a24446748059014620aa033c7cb012a374c03287e90e9a1f9a02cc7cb0f8655a46e3879d024232dc0a380951ba6372c0358dbf07a201946748059033236ea02cc4b1095e01641ba84d7109e0aa468d4065802e051c09080950f9612b42558065196e374c6e58c7f0d2601ac6df83d105de063403384a119d21fa4051c74d04d501ae1df955080cf12b4255818d035e06c425080670fc249543e180a32ad203e46e34065908a005c0a3809500ca388464a806b19fa34c402182091bea029448881af036204cc0f1406b812a38840a387cb008208246fa80a507a222846f183611ab201843d3874d0fee34c2032c0950f96019402085d9011e326a032c84500ca02543e58d3919aa31b43d7930326321f840358d0b0f3a018468f4065812a1f2c02185d91a0a326c981836100ca01ac6b082811bd652541c28060908b1f2c0908095199e33241e288450cfe0104ab547e7aae2346a2ecc5110bb11ebe1e2955e89730e241b7929f09711e3e3e58511251a1e5c3f281470412557c7088df500be378a33fc7cb0a22048404a8ccf199217661e2887b2abd115e64a83c51935028e05280a3111909ae3fb8d1a84130eec3d7913c828f1f2c04a8e0b1c06051c6e183c52abe1f943cb85651a4d051e3e5843f19ea12b4693844f086237fa090c1210f96025470581471bfe380c349878f1b86115c10482a71b51082634983cb095608243f2880d0fce20a4135884e8397068c3fb82a90bb1051e70183cb1089048609087cb0cfe00f428583c9251a1e5c3f288c70f361d3469895791b5d04864948431124a19fc3e581211be255a43e387e3118e37d2090c9290cfe1f2c25684af09560f341c0892d039604840a38c1d07963844698844f1279051e0a395690f9a1f1c3a687e3118e10fc69887f719f9051e22e8ddf00c235540a38e130a364c720a3c4b1095e14a4a128375191e014c9ef412188b602540a383cd0cfe12c42578121182a30dc2c68c3482430f341c080b3095e04844678885129628fc523858d1489252e36181c3039a1ae4257894b275a307a4a5c0b7164616345904885879a48ec0fa910a83970f3425684af0396221461f8a430b1a02dc620837b163d072e22d81ca925b1e8c3e487e52ad2231c70841cb895a12ac601845d1892072c55e49298cfe1f2c68d89290796372a494cdcb2abe1fa43a695791b4124963e5867f09620f0ca5387b50fca557c6e583c30962529c3da87e52abe1f24ab484311c21018625884af00c1239e04b84b1095a249233fc09511ce374c21f8d05007238840d1867e924b0f04aa988708cff025421f8d050f9610c469c8e17055252ecab4405f88aa0fd41bf867f00be132c00648e78f9602544738e172ad21f243cb92631c41239e04a8e21012a1f2c25684ab24c60f1c3cb87e5093e068cab648c78796557a45fc2331a3522366b495771b7d21c625684ab0782555a3c7c4ad0956498c1e3950488af10e467a43b1877a34ccaad436d9982380c1e38dc28333115420140bfa53e0db204ac2550f960ec412882550f9602540cc851f06c64aac01780bf195a55ec6598871197d02fe22b8d0f1a2e34c4691957724d602fa22bc7cb118e1f2c25684ab08ae0f046d387eb0d2e069c3a587e70941115e3e584571b4e33c43f5878f034e176222bc4b1095a025c1cf87b90e1e1d3405f87f70505066612881991a3632dc01d88be83330944018888d08ae06640d3957b197e0a94aa4488d999234c46fa83bd11190256128801704aa1f2c4738095082200c41fa8925199234c46d784fb1b96378cabc87450f3a0dbc64a93b3070e075c70e49258062094400b84570332069c65b957b19760a949d983870712332c0eb8c60833336846598d171b0e0f1c0cc445788ae36846598d670a220f1c4924457895a12ac34b84a10fd21f943a6879708ae329c9318d1a88af0a94abc9495196d02566608d6d1a4e36a47018dc3012a144c22b48e784aa1f2c25684ab0a3e0d8c955802f11ce36a41058e030d2e128469387eb11ff1d343f448e78a3e0d8c00995b9082e0b6408943b1876e09441d88cc11ada349c6d4803b2af21d2c38683ed1c050ec612883b7079e0f6439a83b1111a32dc6599621195d223601d88bf111a231e6fa8d7110e236ba45fcd691b7e3684438c8710fd5223693187930f4a4954152955b1b4d0ec66538d1b1a1e345c6988511012a0ec222bc3c70763069c1f740ad870e0db2054c3cf07620fd405480ad08ae103a443c79d0f264fca438d27d2aed1f2e3e58d3c86df12c4257805907120dba1ddc3bb2ab91f2e4388e290f9608bc7808d9c90e308cc3e5c08f193d1cbe473883483af145c1e78579286e104420b83f70dd637e40eb95b90cf209a237fc00d06fd173e04081ed0fe21fcc394815702d607244a344578996115a2a1cbb10a860b2225acf4703464302242d0b503463eaa115c72f1f960a4c37f41bf837e08ac11182311e9908ae7a1822b1e650d4e16b80aa850b01ac2e74253850a0a747e440e9917e008c074418b88c207dc576840b002e05e434486f1067a3c04a8f84410b464eac5d886ad0576524433b861111fe) (ReplayFast.packedGroup 6 0x28c0358067000a001c02c84ad0956371c1c383891c26323c02f8ca51c2e355403087a30f421f943d983bb1be20f44177818d1c220f1424f40a3800a026c051808f191d028e00280670136371c695888706dd026e219805880d701640ce800580ce001402c8199000a55543e2879f00c235240358ca500b101ae0308d49000e12c46e794ad06c231fa032c22d19b1001600287930f3a1f0caaa806a800b12b425780652aaa108420f800509a60d641c3812119ea340402f8d05291233f2032c7c50f3e0194035c0ad00c20164035809b194a110466c409b9a024c646ae406b86de048463340658f8a1e7c030836f00b201940358c97194a31c2035c0650f8a1e7c030805900d635446528e0680d7010403287c50f3e0184003806b06c23572035c061000e0d8402f8d612912073202fc0590cb6001c99283dd02f62292003c0bd028e01ac04d8059095a12ac0eb83c7000e02fc0d1849f0fc21f943e187972aaa20fc18d805f079e02a46f3865b0145017e05e81471bd6017c70b40bf8386051c05e812119da0fd4ae6820919b2319c1168d0108b65622003c06b01360f1c05e8121028e016405f80071a02196c1018d05107e06fc3c94203879e028a003c06b01360f1c25884ad095e12ac0d1849f0fc21fa43f2879d0e1e1e5c63584cf06ea001c49f41d7817a04840a3809b00d633f410182091bc6019470e81cd002e1e740eb8793107e3882104c147038602f41fa845b0489080e0908cfd017a051c04d806b00b232542198e112aaa1f143e4879f0f2e0dbc41d883f1bc638742378e20839b01640308ca51ab106fe3ce8061194a336205fc09b0a0e01ac01e8387017e0d5a05ec1bf024201ac02c81cd086602f20e6c1bf00d60164aad87b50fca160404d806b0762141c0908e1d10e234020e1c4ad0956080c60186c30386073435c8208840709ac04d8351028e10541d383e704061b0c0e181cd0d7212ac1418269160627fc9d68b2a850704840358da70506239c6d7426b882e051a134c12100d606840d38cfc8413311c9d68a48840704840dd41bf813601ac1de83c71be9051e0a3812119e9051e02c8147033b10cc6ff4147813655543e387e306a201ac25684ab06da555c70140bd895a12ac6fa8cf12ab237c204dc059087a026c03580591b86372c0858dcf0a32156c6a480bd1b7e0f0413587b90f621c3c3cf80611b7614d42ac8d1b033a00ec6b483ed1b4102f66e58dc300b21b0c0e181cd0d72005c6d081a7037e374c1e581470d321fa43f2870f101a02f49d68594837f14641e78579014650dc32b82cb0d4a09a20ccc44119d1042e68d82330405026e104810b00d612c425684af0956026c5fd8bfd17e2102c5f28a35016e2bfc0bf85b08137042c0338ce9041201ac02c84b1095a12bc04d8dcb034606fc57e8b0111b62bec1e083cb1b7e374c1d5851d286e1a9c33c81988137019c104806b00b212c425684ab1b96026c1ce8c0317ea26042ee817f07ea0ddc6df84fd07820f9c5f4439d80ce372c104810b00d612c425681f5036a05fc5f9840b07ea2f9c1e08dbe8137019c6e58209021601ac02c84b1095a0e740bc81f5036a076c0bf8bf308162f9c04d83cb1ba50e7608584ad0956300c0bf81f303690e161518b0a84d70f04aad420980b210f46e141bf896212b42558afd160610145804147895a12ac0d386990945042e0a3810b037e080e0478c7e837f042c02c8d1b045e08946c595a31a91051e0858dcf028e22fc63f4199882e10440bc83f70c562bfa0a3cdcf1a36089c98c8d488243110402c410b8886016207cc5d7021651fa035c05900d61104651406b9982016425884ad00ce32dc020806b076e03e466783cf197e10cc66295550f8e1f243d98797073a134494640f980ce32dc020806b076e016407c835a80d7016403580f98f261f0caaa8433198901ae0358cbf00ce32dc0208cc92912333c2bc80590a3a50dc4588031040606fc051c57902f652f2035ccc900ce32dc0208209199e0ee41288cad2aee49543c985652af5019e21e805880cb0e1c05f85d280b3048403380592afa0484033806519461f2cab38ca680cf051c02c87b70862019c051806b1c2602561198d2a80d7025403595811c39025604a8d3904663892035c7cb0b9601640a384ad095e559c0358d351a46514c1c08d1e8147019c02c8147086201943db80950f9612b42578d051a0233e467e85cb00d6514c678838119d9019e02c843100ca02543e584ad0956019c6828cf919fa55a4349806b0f8e028c6784067811e019a051c7e3027a0634250406780b21f2c2569575089e31b2032c43f00b3019404a87cb00b200dc33f8067014603e42ec81991bf60ee41354199828e02543e584ad095624440c68db50d2e0a9425088ff292903e61c2805900ca00dc05180950f9638846d792e3054a1d149d992550f860e24ab4819901f10e1602c8065006e19fc0a38095076e0f441358e21041237d2135c7cb0a224a343cb87e5012a12b425585d9093a1a5c6da406780b2019401b80950f96019c13584b924aa1f0c07c956903320edc3c78e1709ce35841128d38833319fc0a380950f960e142ec8e17033235d21c2c147012a38847088209033237d2135c05900ca00dc3e587450fee028a07cc0950f96378c2ec8dea814702543e58d310bb234e2033c0950f96)) (q (ReplayFast.packedGroup 6 0x1f944599082800b10c40e5800f06d60d1c934850105de10fc2e58105215a42f47d68d2f1cfa0d641bb81030066159c1f5907d049e0a9c34a875520921c0c1a48823105207fc04e81910b7616e402a86f30e7e1c8c1d280010a4e0012082c4310396003c1b592690a0210fc082838106d9041621881cb001e0dac9348501087e0d941b6837707d6041473b8fa70c2a41da1b6c8d51f5214ac83c436ba4d2140421e90bb216a42ac349838106ee42841f583bf049e411cab99458820b0efc082400f887a10c421f82ef03961d041bb83eb0702161c35783a107360dacb0882bd001e0db21d0c43d086210fc17781cb0e820ddc1f583810ae20afc1d0830b0b0e1abc80c92251e2e466c8b4869502c22a2a1d0c5870d5e0eac1d08f21245a08d48b843ab857e15c4007c38124d21404007869317420efc1a282331cb63b6401f852a86d710f4218843f05de072c934874106ee0fac1c0850107360db4007836b0cda560c0e1882b1cb61d34971436b807e14ac96990ec801f0e04468800f241608cc785400f807e040c0fd804d0ace119ca2287b50f92108422387bb00a6003c04e836b049e44221b6c36d0743172c41c839d909a20ac3a692e30fee39821cdc30b244608cc78b430b86162344900919f06d700fc151947486171a4c185836b1e06536c72f436b86161a4c01a8233254a47fa185c2a9054a3f920e5c2ef087e10f40e5830b0c5e0dac1b7cf851e7a08cc71f436b86d60dbc7d48d4520f10dbe34992c91cba08cc809436ba16623442878103020e4662185c1cb06d610fc177843d07020ddc1f5830b06de0e6c46881a30376073a1cdc3650a161a4c082839b259240241198e5a87373e9c6a2907686df161c1b285e106de3cec0828f4686df0dbc1ccce4904663e5a1b7c5870bc20d94082836f1ef9041634985cb0ace119ca2287b524aa20043e487e5101219c4212841f093a12942c78617020a07ac229430ba4621a341a385870616140c85e8fad1cfa430485181030b96159c04b94a70f6a1f24211844700c640dc1bac1fd21d50c2e185836d9e4208cc916430b86164d143fb82931d2a14e49698fc686171d1492a94a7240608cc78241cb887e10c421e81cb1f164064912920f216a1fdc1c083770e8a47f41f5839a83970d9421e8431087e0bbc185836b06da0dd40e58381214208cc78141cba01e42ac0e5921486eb10f4218843f06ca0bbc1858375070f42ac1198f0c86eb10f4218843f06d60d94177830b06da025c2b3837521761214349837707d60e843da87e5094e12ec20b43778ed2103a1bac22704660874749436d9e7e08cc720436b85de0db41b2836b077e0f2c1b78f3b07023cf21b7c5b70466150471f83f51c790db61b282ef06d61a341e1835904663c3c1c08f0486b342b41c090a2863750d42709440861742dc1b58f8d2036488c0e5922885df146c29a87d50abe004422e94228597039426342ab913a1052141c66d0d2a23d213ac921232d09ae3408f011d2109a634c9198828f1d0c0bf867a81f707c42e240398072068c0a3400784ea001c7e88f9f044a08747da400781f63cac0038fd51f9e0f1c13a8fcf1f3e0e249c38233044a3f5c7da855b0a3215c2003c0071f3d07e62189406800f07e47eb8269000d07e628d855b011e23b207dc25501f63e7c2c08fd7000e0d840fc40fb84d63f3c7cf80431faa3f641e288d101f61e6c3a6928f1f9909ae7e987b71fae09ac13ac08f1ca509ae1198f9e84d31f040fc40dd80be0372122c211106a1afc1664209841213b447d42099cde316c7254203a4321a5490d41cf84062c4c0e78b0d13f657bc52e41cf93f6080c0e78afb0406116c58881f107ae2c4a101c9fb041212ec52e894116261b9c1018afa8413225c58a4203aa622b4a0ebc07f266d073e17b8a5c839b1a4c15541c3854a144c2e5958308ce208c41587c30e9a0e642124075803601d20dfc2550d5d0676333868b0c5221520ccc5291df505ee01a94dc828f03b4384943c82430ebc45e8a4b091a293a085d06b0f4a455a07dc511251903e6372807f05ee184c9ed40bfa50a1dba05eced51dda069472b40ada16245941178f128153177c0f986ed067a4eac15793a704f9026613a925f0546537a002c0050131028e002860a8137001492c4095800a504a033c0050e0d019600281ce80bf001438240599c56179415180e0806f1a2c44f40078466394a002c037000a016429a935c800b001468f80051bc6001402c80ad000a00dc6ed805f1bd6001c3db8dbb078a01642b287930f86555405e4037800a00dc6f380a90466347a01bc03701520194033822f1b2d019e03282330151019604d80650152016469a8d2b0146110466a406580ce042c6e74037815200dc03388bf1b9d00de0548059006e381c0908cf50146067201bc0590882019470e8d01006e10cc70940379a6a02a401b80072aaa1f243cb856529120edc1dc8e25119637da032c059088202a404d80950146019204ac09501530164054808f18da02fc2208c670aca1e4c3e195550866323a05fcc8b000a320c64a8007076e115c1dc88cb190d02f62208cec815b10cc6ef40a9800a001c02c80a9087a0a146dd40a980b210f463f40a3a59620ea035c01704b1019602c84ad095e20ec3c987c3084203e407d8cdf0a960b3c0324061802e0c2a002c0590866) (ReplayFast.packedGroup 6 0x9a62e793fc84cf163436f85f304d2358c2de86bb04cd09a62f986bf0d7a4a543224267902e1a72100c3410b4907d69f4858d10f9077e10e853b080d01e603f808300f1073610581ce83970f2c0e741c3888219b20d6c66d223a0a74143904e8333105420b83a9081106460d680fc830f060c93c415fa60a0754975815f21c215d4194840682bf4bac20a85170ab610a209ec86505c6217c652822f10ca0b8c42f813d0a6e3b9414f903302be3b520b6c0432b95057e77195451dbd04f609e80691db504f621e8ee5053e04f471b87b71db504f629b8017027a3b8c93a86370ac6006209ec513268a1d243a388011016073476f413183764c6c0e7411587f2501c0c2410585360a6446840378c1200da06fc3cd00d102e626c85f68163010c058409f808200fc6f2409783e22eec5c78b3d150e1a6c06b8717128d01f65c68a2116762edc5d98a8501ae4934410894680d31584230841680ab3c3c1ff921680670d149154001811e0002015c2210c5d003e8cb913f22324054910827123f10006002843f24d210c42718001001e24c462e86d302da10fcacc8416801f10fc000800f24d2138c9598005087a10c41bd802b006601268c9920f215a486c2e5839c8067093caee86a909d21394019841700d207d403b820125d6353c09182bd2a962512007d26909c64acc002843d087e10c4000837b0056099ca19824f001e577435484e9082e118403481f500ee08049758d4f02460af445c834517322e84349938e806757743548417082201a4204801d00ee14ec97594eb294a048c2c1400f831a1404007803304d22fbc1df91fa80671a4c5f783bf11aa462c801852b23e5003e36c91e108e21db434c80b90e020122000c267087a1abc09e926909d210c40268001288e061a000c02b24d214042188267087e10f4a1980050002003c0198f1700923c8402a8e7c8067003c03e803304663eb2019c00f049e08cc019407d868a245c5f74033806642d486090bd214641248219099068e040c2e58529013a07fc33e4001805649a427285010862099c21f843d28660134002800100fa025c85b838b212d025e218843f087a50cc1cd407d9e2e0c2c73d4001849e0004024807d1cfa39fc7418e771cd639d4294875880fb01547908f0b1e4a3ac404e83bf08ce23341d14055807e172c15480551e3a3c140cc883c80ab0aa42e5884f2ac620aa024c8d11c96398472d8e63061a3962000c347049e02e406894470126012408180550262132c264809f00fa025c00081cf126a0efc1c5909281731b64238876d006a01242e5852b0739025e1a3824f01a2511c04980490206015409881a5099201f40009075071641fa03ec1df03a60a045e681150ae101563b2800105460fca000c1fb006608343a2874b0de61c8c03e80008093234433682830b9601241ce8764809301241c58fbb0d8a4022024cffb03863e92015d2690a0210c4133843f087a50cc02a90b9012e489a007c00f1062124c2488bee801f2f9c2478c06800b10f4002843f05de003c13392690a0200ac024805580aa535c05c90231f6208cc73240b9817242fc30a8e80817300fc295922b04663c7a02acf27218e08cc917402b801e099c002802b08b6018c1778054805710c4002800f04ce00aa04bc2331e3500ae20b9212801f02e4007851f06c6004c21f881d24620bbc218843d012e037c082802b0a26560c295882b0e9a55e471782331e6100ae46885fd02060a8c09787210e920e64015838508ca56e49c74105801e2074177827681bf06ec08280df1e6e247c0e783c120f20e0483b410591a212d47a381cf078242cc1c090a881bf48c406f8faf1e5214140d381cf07820db41c08fa681bf14ac0d28505039e3d0c1e090af0702429204bc1bb068e147c1b18013246218d406f8f4120fa3eb486090bd1a42068408185cb0a0a1c740e787c324e2108c23284472b72018c8519037012e0e5c1ba40ed85460a9446840df9072037c468922d1f26040c18340df8a26037c081810704663e3a06fc233203d02e6007851f06c620741778431087a02e485a9223046618d205cc0b90862003c40e82ef1e7e39041198f8c8173003c21f881d24620bbc218843d01be0f040768387070202e478140eda4220e048ff40df887e037c0e781a3034e19b206fc43f037502e6119823521763eac242834d20d2491496982c120ae0a542e6400f85de10c4002800f244e02e40248f1a817308cc85c400f800a0bbc007806300ab0c6c74c400f85de10fc0078005087a111c024810500aa3e541198e4680ab10f40028431001e10fc177844700920414918845b02be06440e580970782119c06f88d100aa040c0d1893101da2f9c5558709010202e206fc4670782025c2e580df083e1f1c3d9839f07d6103c80a41cb846648220c8c43d000a003c21f844700920bbc082815f07021bea0afce651e4e0aa408185cb0ad614b206fc5cb0206037cae34105a462140c7a290c31f623a0486381a30206172c21187cd0f8a1f1c392870f0dee1ecc3f1852d0252057c08290a7070242c2082c0970782119c30e80b9073e129424f84d5010217ccaf5855680ab3e6446881a3039e0f0491083812419003e00290bf05de48ac119808f1e3d0016024843d086210fc0e5800f06d6001485988d121820e041bb90a907d60efc23394450f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x45cc289843122d6040c083885e800b0edc00280011e6a418c1e583c1071641bc832851f087e50dc13981bb20be10f4a88810515c1008614388f8803b1994377833d03a601dc10a85372586007410e85812b5a023c0ea81e505724bac0168545025a156c81980d9057e15c413e829b0042035420a841700fa025ca6a85a704de0e8c188825680fb2ecc075807c81ab3b6c78a8e5d1e261a540d081a517762edc1b48a2680ef1bbc332833d03aa4bac00b812d01aa105420b80770a2e15d418f40778cca00b42c082bf048616040168665011e4c0406a92eb082e0edc03b857102be095a03bc2bf049e15c414d807710b6216203bc5710f4a01da06ad3010cca10a203cc17b041901de7388e811d0639cc71885971c9501d6a7988e8805b1994016405d81ce5012016c02d25d601dc20b83b7082a160428b86af09ca023c377833d03a607440f2845d0572047c1218545086a01d42d386d307ee120c1f380b3049e0c7402e84fb07320a6c18c82fb041e01e4085829d0e660352085ca390e6628da03cc083121e2f6c0d48731258e4b343f7883509822d6202ec12100ba0524100807901e61c5438c8729103e05949268145188501d6329802d25d6105c1db84150b02145c35784e5011e1bbc19e81d503a6074415c811f0486151403a83e708121204059836500c60854144810b030a048403c80f315120e3a085c10b04520e6203ac417076e105435783d1074e04d403a811b056d04d635792350237064c12b4077805a1bbc19e81d503a60ae497585810486023c08f80172a2e37342ad9431082e066403b834f081208541db86af026a0e9c08d807585360e6412c871f0242052437381fe805b1604377801705560a0417f95f32a760adc19e811103a60754187804b04aa0ec4063802d011e157409684f1058e0b343148075086a160435783b7048618dc0b683ab0df211d44878c11154e0e7460643ab845e539a0b6c3ab02da3baa166c2ff05990ec615582ff2a760c3ca23937508510eae8f287a51d050c3e155953b0486023c187825107d221240e7815d07563b6a187c2ff011e095c28b83868557199415c804726ea4d0c748416d9cf205b478642438cca090c047851b070d090e42e86ef01be14c433292eb05560cf20afd2eb0b0209540af86c90da61e1419e81d103aa3a4412187b7082a105c1e8866b00ae0c3c1d142438a8a3a442ae812d053625cc36980b3082a105c1e886af07461a1c1b28481071e11543d487ad0f9e1c6c07988d282bf0ec45bf8a23167a2a1c0af821104850ec62a292eb04aa16042b086ef2a6e0c2419e85a703ca535403e43a58b1a125490240fb8b56035c07d437d8a1e215a021c0432549027e04f8fa286673bac0b08ff085b307b404340dd849e3a7a01cc1030071036628b86ae81ab02144f6409582e20ccc17b807f0dba07a430b814526e636ccae8923f01ba1c9c2aa85490a9a17b406a80d90efa02542fd856d272d0b4e06b8b9084f34eac018930483ff07c470488690d69021e06b808681171264045869f23a217bc0ff420183de5352089c38700630e94089877b0efe00c42d192ab06c6005442184b304f20b6459f846108b619d4217837d04fa0ec2089c3a508c2210c1d2811306fa2cfa089c827074a1bc418080170ef61dfc0188b3f0e6a0804aa3811311162294a6084110da2189c1698011002a0f4c20481db082610bc1d8c1230ac2023c45c829b1e32013c72243af859e24aa1d5ce3f034e3c3a1d2c86700621dfc1d2843f0376082c42184f7067207f410e81e100420ea617f939480432b845668aeb13ee008457443a590ce023c780858a82bf2a1c1758b7e823718e4144811b0c0500de0af8036871311fca8d41df843201b40ef431f863e0d3c44942db87120b6c75e438987120e3489d43a3880e0f4420443a183e63f7c0738f90873f1bb40f993a8873b28f40f386e72a724e8c5af439b811e2c621ccce7d0f4a3bb21cbc3db00010e5628794e2870f193c2ad8e90870b087481542cda6023a42143c91d046208bc722422d864e071a115c235045a0b32038c22b00e20a7c1434381872a249a1bbc1b725d50dd607392ea836f07cc0bf87d101ce06da1b6c2e325d5071e37081c724d909d64028c1284b32a1452c84991515078e48c836c83bb09d48cc415187fa1042073c1b1274e005c0d780c303c601bc0ee80cf02720964025837508c22cfc180841102a2039c0b3437588c6105c2cf4259886a030c00b845d02720964a4f830086db390c4858f1e86d700c412b43598e8605f40a3434d87ea0f9a1a4c43f05790d1e32090b286531b8c49941fd83b223ba086c1fd02190c562be8314820b041429f40a988fe02a203ac01100e905ee021817a829b012c0a641ff83fe20ba144c2810ba90a1e14482a11f3901c64688071050e08aa18dc64111310c360f8888283571b1c0d5881501660c2e966939d04ad0c1e33c86a285df125495742a7a9f217fa100c73504010a7604289ee8537552caa7429985322ab44f28aaf0b7e29c214cca9b155e4bac171846108b62ac45548175106e201ca908a70839b073421f80010c7a057409841cd839a2294451851f06c60044a1a92c30b15073628f92ab04aa0dec0e64295853a0a5c3364283a64a095a04bc097144509de42494370b2109c6138804300763d9a138c9232111) (ReplayFast.packedGroup 6 0x46848c7843f0cda00e4218919c813710fc33680410166046c8a68031234e468448a81bb039501067ae8041023645348ca8031234e0e5c09a40418136046c8a6919500820f4483f80d50cda00fc01891a7072e197c8c0824f06b6441c30d87a508664acc1408889011e43b4a0385df086d026e08d914d232a01041e880d50cda46a4077809a81ab039c2394041a32a010404dc3972301010612780410cda46841a8811b229a00c48d3834501aa023c87681b308760f8a020d1a1220e046c8a68031234e0d148c78db100820d6c3c9879524aa202ca2c943f08da11ac928809d0a1a159c0c78d0d0ade206c2d4868f01c6493404d881f102a1efc966877d27020984a0185d1021904d68c083c5234104ae1da82c28237023c431410b888246a2077cef720fd03568d3918f234246a434980d52c3a1e5206ac56520fd02fe05f835a809301240ee40a3a51e03543a484d90a5d02560518f3d012a19947a9822f011e38fa04ac0951e79028e047856106dd025604785c080cf019404a80a280cb28e40328c1102f2062c5828beb25d602dc1718b5b154605e458281e900fe0b6438a872926e603ba032cc0f180a28e436e8067160a4bac5518b5b05c607b403f8065178a0be45c785f3247e03be22d8bfe80cb035c19b807f03da050c10893eb0ef21cb438c806502c6042c0774067981e28e40f4811b02562e3cac88aa3178a2d6c19a814304224fac06b806682571ce45514095981e158451c80b717d6062c608898502562f7422d8bff012a2a8a096c1fd0156059a095c6f103ee1a140c48197058a094404795fc823707dc378816f02e205cc5ee8c050d0a028c0ca82c50ac2044e04790ec814707dc3788113014605bc0b88bdd0d0a065c975824f058a3c04173411383ee1bc49758031057630441938325171e2f7417f8197011e563c2b0824f075e16da051ca3903d2116c5ff8aa3028a028c5ad410b8166047c0b785b0820f1584327407b80f652141c691ae820b116c6004103a502118a078c097000b0f6400240eb835a04ac00382a3051a413206cc5130729019e3ba806681ab1a541be40ad84463a6a04bc3510001024e078887280fb14d4360958880ef110400340698aa61b3a02ec299024a073a002c43d0009015604081fe809315ec1014001800200d621f8002805f143c10640118c9e160401740018006023c000803504d6162c00884e10a42086c27b94eb00a9004601a826b0b1601240088dd10432043c21e82bd00ab0bf445c829b1e210126127843d006a00c435784f704d6162c10e81bd03760124a2e820b00aa53ac0ef81f9089501565708aef0eda1a5c02a4049806a00c41f240359d221a043274001811e000c000843d0c9e012405680352b9e4522024c51b022500d601788d5006a397473c87eb0e92200421886e8806b00bc27b88d5006a10c47d4850b11aa42ac2958048806b142c106822f0e92001c40087550862457a017d0b31e2a08bc8b34001811e000c780858b0002003e1678339067624aa000c58b03c208740de803104ae0004a0b83d506720cec59f81fd0752003c17e8632801f043c46a80310602246c32f862f001e16b434c8fa9254a400a016c5531e21000e8448003238608cc0478eea800716048e390891e02455414f802d0c6e000c8878251049e45ec8e28f6704e21a542fb84d910924da2016c08f1dd600b48e28581238e000c887908922f64b8c3a28767045e192c8aa93752602006c16082cf226609b418194190499000e00191c5005b00c48aa9089044608c487982172385000e844802d005e00d4775917b00d201748aa8297000603548e340038ad2143c34a807724a2091c0018093041a1d243a3878910160cbc94e818d076e211a03bc6950f0e2024197929d031a0edca24405d806a3bac034917b005e039c9a182ad056644cc39d91c6806b422402e9089006a00bc2b4850f22f601dc14082ad0566083489991c711e21d1203bc02f00fa00bc03b8f6722f6039c0259089006a15a43f582a50e8a23c4226913280ef422401a802d284e49443a28233238616048e387eb22f501761179154805f3fc401791c3011e3bac1199088805f00b48448581238e0aa43fb87490f1245ec34a832a805b0c0c04b80d9005a017401791bf057e499a017d089238e3fc4017915480bb01dc7b3804b005a4554844822f04463bac68190f2805b025c03b8f67005a0444156805c805b03648e38097060642247f887f701d61d143b3802d011e192a075d0890fee1d244009439237e1d548bd40d9812e0c0c2c085df01b24554157843729dd036684480d58b02197204bd133060a45ea03ec441238d01de05980698b0e58b2027c63b0c7e190404d402f905a023c199402d85820b3c25b913280431e2c1db88c2800b001440e8001006200b40349547086200840278f191cf608c4765402d800a2074000851f06c610c42154005805e00b440e843f039a0004018843100ee551c009807d20d60014836407da462025c03e82352189025e11a8fae80fb01f411a90b680fb0a840b0842d0dfa42f423284672b72429203bd0af216642ac833842d1f5100be016843f039a000401884310faa01a4009802f216642ac8338f3d1f5242b42c9816107821bf484f84652b7100b640e851f006200b40348386805b10fc018822f000e08cc40e80010042)) (q (ReplayFast.packedGroup 6 0x660ed80e2802f1a544974009801211742b0808f00c200c42d0809b002e10541c340178012005c06a8116802f01842d180028013041c00180170012018401884630dde007433386250031005e3068462801300c427984e508c6183403e4003813204b403085a10b3a094412a808f002e000c018805108c6024404e8117043a040c00480ac813b023c01880170da902460ec93670121026600b812d0ac2023c0018031013221b408b902a813315840188384802f00c400b846100c216742d0807d813a00743778666802f000c0188581002e196432883412b2a1474001803105d211840478035043a042c0ea833c806b17ac0294011806204a2001c255027a00d4001841508220f3c1ec85a304fe37342924003811e00d4001801109ee06ec1058ae0802300c40084003806a00c400185330b0210f404c4003806a00c40088003012e1112001c43100062cfc03e4035827a10fc0888031029200d422084350a6601f423080fd01de139428b85a104fa0474a03847681df052401884410a6610fc01a807d08c203f421a813501de04743d283b712ee09da09ac43f029200d401884410a6604fc03ec061011e04d41db85a10f4a1be403e925e829304b420a413d827a2cfc09e84c9099600c419e413d8062023c20a813d002317ac008413d827a105404780311d2104f620a80310a82447c0788135042e0e6a09ac587005228645c684eb170d04c612a8020825b07dc01886f10679041e2d18061811e105c0308031006e041a030c031082e095412880610253023c327406191162294a5e828300c215dc184411d81de1e94456831b22b9045e0ef8155079e105a086c5c7030d03be857834720cd0386553805980fe28f2019c6af0c1e0aec37586ad0cee00cc1d98023003652445d88315075a242437586af29220ba49758339167e160422d816707ea056c16a80ee80671abc21e84a9042605e401981cf170a04343368125053100ce35781790dd61794070858100b24bac19c8ae11292069445c8032821b073c5c2832117b102c617c8218813f52440774041816205ec04f4017802e0102085c017063d01be00b806e81df005c2a140e3802e237a05bc017059102d600b895a815b005c22c40ab802e1b6a00cc0170031027600b834a812b005c10f4091802e054a03ad20904663c22028c35f00a1014e815858100a63b4c0568e8280a7439403a40418b6616d427f4009802e04742f48009063d0096738804110be0094876800f1d6a0a4c14881c31dc901062b08e710cca04f4760402f86720102013c0310112095a012c02510be00c400590ed1db6087476b8029004e1554048839704ad009642f80311dc6002c73882270a1243b443085530b7216ec2a3855100623b8c73880910d4238dc750856903f63b6c10e8ed70672003c19d81fd1d6a025417f82f9043221540298669004a1d140179495007e3b5433680e70b9100961a1879d0e7e0dcc1b885d1004a1ffc5a54095868607ec07e82fd04321d0c42a8053029a19a4336803f020208343a2879d0de60dcc1b8809d004a12f459b40918112078407e83390dde0bf43a1853b015502260f082f906720cec303853b0259019e0f1813080cb0b6c89b912f07163ada014c0e3160a01946048985130e00a451c806717ba02241208c10811300a45c78a3901c62c1403288c52a322fac20b8255016e0252033cb5b00522e3c02d8bc50112304419b8067180a038c5828065181228e455180d70286586a044c611096500a60718b05005202440e88089064e30449d5825125f9024601480e3160a09e4608832701132a8c033806501c6543c0488a388053019c03280e3160a30246028bdd064202241318265178a1d6c60780b500522a8a044c06700ca038c5828bdd0642301460492ad0f061cdc0448aa281c707cc55180e317ba2e0c0be82791fbe039c3eb8c1105722e3c607825505ea11041fd40e381c62fac03380ef0376042c376876b2bf617d45c7803100b2503c357410b81de06ec0598aa300ce30140328c0901c62fac2448c110dc2492c51c40ef954603bc09c8b8f01c62fac0328323182257ec23f837b082e039c42440ef82722e3c0338c0500ca30240718beb091203bc60782f50c5a452c43b8c1081df0c0c14081f3274e564c9dc8bc481c707cc0328c0900ce3014a0b93bd154604e45ee8a39171e0e7c608848b06460246047807f1dbd0196230806500cf02441bb809108c2019a048c10b1812024460880ef14722fac0e380e31609042e60480ef012230440858415021a1f4c582410d8932464a085c091182228e46048985130e10649b18b052bd22f72048c307171e187c58286ed0cf24ba43c886ab0062303c98281d11546024409282f50876001a077c0ef182219e430f830725d22c145c7803106424c145ee81d104a20c72077ca391812038c58293c1064a1fb45ee92cd032e2d6c11f80d70ffa49b45fb936317d5038e51c8c09036e1e1455182b90d92303c639886b17fd019e0338b0481ab08745598116813700c4815404185f21d0a01cc8f711e5002e8d0800b0cda042c01c91810082046c8a68031234e023c83f90ed043a19cc1e493870526003c895400b8236453401891a7008200e48c083c9007a14340598915107e1e6c392870f07de2144005812900fe023c77040398082465404d83b7079a) (ReplayFast.packedGroup 6 0x122c4f5817f08ba27a49ac89e700320e9c0628094819302944f6869b0fe6201c05ec9e3014a27b44f7861913b502960278043006627cc04cc46113e217cc4f7845b13c627a41f889da809f166c027876b13e5013ea9d89f1053202644f6849513de163409c80bd014a276c2a883370b56013c44040bd8cde3f7c4f040a5aa7627c414c89ef013227b42a881f481330a644f7803313e616344f7953b2b2227c44ef89db0aa216ac429881508f5020603f84610102020c55240818086020423082e30be601fc04c840b054e020c3248029153a092441b409980860204193846105c60a64153808304ce00a2040c033010600d2021c099017a2a1c02181ed00520204019800308c203f4975808f004a0b8c05286dd08b62ea491f86951aad02f602180a508c203f42a88561011e0a6c056c0a11e39029602180331776118407e809908b62a2caf78bac8133010c230809901fa288c0218033144e02862a892eb1e020b8c00586990d2e518c49b4099813203f4511855101de002a04cc04325d600c407e8a230066289c2a88a1901de026450d858d2455027e1fe81088133288c2a7804325d600c417181f70de200cc51384cd2456287434a887e812f1544a6a40438086026404b89dd140e052c50c40998132027c0218b41006e028204fc0430132027c050c0fd01f229a204fc0970086026404f8acd27821fcc0ab87f10e5212640f88a6900fe4bfc1b481c9273205940d0801d0235027e04c8043012e1b9c15c959314d20b8c0eb8b368133010c0f884f5012f010c04b80fd14462cf406b830d0051025e511809701ae2cf204bc043006e2eec5438a2303e22e440ab87f30d35024633c809080334dac369817f26ee0e9c06581830031025604b81b48033006404a8408812f120421c83e680eb0f249c34043811e01d45c68bb30aa6288400480ef1676002c2d5804300f702cc06b85ab1e46095c73f823f268a4b9c3a48763259a1e2438c881501ee49340cd833080872ecc5c685531e22105c0048f23144203cc7228719019e0334083857f103e39fc78e8f071dde49340214075971a020c51040679ade05d2032c29b064e243a019d2eb00ca10f4033808f00ca1604018818b0c22116c01980130159019e018818b00ca1104047801302ba019a032c07d0d5d01665e982eb158d0046008813f001101361cb8096808b00d42aa8274806b2a9c01a8c0d06da0164010804517be00d4606804d00ca0dd47ef4065806a4f4c606404d80b201345c98a3d161205a4395815716be035c97f404580b20114032804d80520bfc46e804c80cb011402c8a3d03da01d45e4900100c901d601a8c0d147a00a417e8c132bde0412032cb93006a30345e4826528f64b5c600845f1825013651e81ed00520bfc17c8c13179215446dc404580b2008201ac0e1147a00a4af080d716bd00ae2a88a3a804700a451b92e716b100569a483e68027004c00495190046033400980450096032401a8015037e183c0154035801219e4974402b882e1604015810f29520e1c167858a8047004c00480370d5e2ec4a8c860f0c0a160401183010dda4eac19c80b7006a235c07485e308c500d603a830080470134afd801300121abc2c09519049e00d400d80230142029406384db04f64d6c22480eb044214e201ac04d0026002435795191762093c01b80350882019408c8075843a1ef2032c2dd01d60b9414d8004806b002401a86ae809b004c004803706c20a142b086af007b183c30286ed013d004e12a81790dd61a2435782bb2a32084c5d8803d00260054022804d0096033422488b70b02093c0198065043a01d2032c64d0ce618c403d82df0dea01940d28938807b1abca8c81790d121604127818b007a03444808df925d610f40fb88fd013201d60208e951d32071403a8569039e057408580bc822327cc5648acb158a050453d410b8a1a4a1c1ad410787a200f2081ce990d2a037e49381590701037636b8024817f021404189f08137039c226809a80eb38ac05f80dd077201d206ec6430466475205fc345078a0efc3a94077804a08cc005403d814a0342010c08f000b00847618ec9007a0014768403d9cde01dc06e8ecf1da600f400387f70e92200410480bf1c6a00ec01286950146154409d40dd807a082476980bf1c6a00ec2c38ec900423b0c06f8ecd11c24a9476340bf9d9200841cb8ec280ef008421e8ec2807b008421f8ec2804300f4768802105020d4473781310f490086010803d00063b42010c0771da63b3401e8ed1001212ec1a88689017e38d401092630f2e1f9425381a7004901de7668077017f00f412a8ed080ef160476785071c6a31ac3cd870f00ee0d440108e35007a3b440d182510be23a7a01ec351017e3b34737803d00a6040caa240bf9d9a0f147378905004a1a6405f80dc82070a94012403d8b0e21d471a810301de3b0c01e850d11c60d5c9c3879b05021e3401282a511360a8c7698eb3000e04442248303020e0cb434c8ecc820f069c76641038b0e21d471a8ec31cde00f410e80250206137c76641039d86203c40887990e9a32ac947808d0b023b4a077c01d0ac1038e3369343004902d611990f4815b107442084031091027638a87110eea4b34122409b89b602d201bc6090d5e00c401b409983a607f2048d2e900fb04b400440618502176a028c08109f1))) (q (q (ReplayFast.packedGroup 6 0x341038f60800700cc001843f007e2cfc26484cb008a116c00d80cf0ff2005409586fe8037116c21a8b3f008a13240198003007e118421f868300860544201893100ae006c035803d00f6019a02bc1330fb601bc9d788c8808b01140198003007e118421f8043023e116c023837f08160fd44208299039e03a401e802911ba1f745f68d9917c90116025803f08c21104021845b008e01840318383060214f404d403f888202143578057010a00fc0228f01008e10fc220808f00860b8401a95fd04320bf443640459e020214220808f008611840228035167e00ac0c880650be6244a015c029001600943898081005502160048033000500fe02b843f0882023c02180ef25d603fc01f4057887e023c021844100ae00c478080e705c20dac3578087010a019a043c08f00f602161f38585015e229a02bc0570572158202bc08f2bf6000c220804301fe015c15c88e480f700d41918b83145e2a5407e8bd880cf0094483815c80af1abc00283fb011a038201fc0090086033427d86af030a193c062810c807b020c01e92eb011e009402b856100623c8c01e803f0066019c07a8a5480cf023c01280570ac200c4791804505f20b8c01e803f00ce0a040198f11010a391403d8a7916f207b436f858d081a2d942058b66810b02cc07987150e221d44966823b041e021c06b8cff010a2a42043d5fd16f102160f6953112e21b7c5eb406794a22b1c0f692eb2b222dd41718bd30286084404e8e97010e02cc0134057807e011401e8553054e4bac5ba8a512b220b8c06b8bd3028602744a3403f8aaa15840478085000a00c4791803f1e4a011401e803305f2009434a809500ae019c0f68a530cc2285204ac01915262b243ae8a7a80cf155402b81431b7205ac35b86e30e4e2ddc52992cd2a7d015e5ea8a2d0b862d3201fc03d06da15540228281011e1584002803105660abc7918e7f004a398c75e850f007e0404106874b0e4600fc09781a51e390116047803d006612ec2b080430006020c0128067008a155479180951e4a03d402b4095804a0a9473f405780063c8c0218441087a398c7778f1d024a049ca4483c52a4501160338083011e02140028025007a00cc00180430ac2025462b804514aa2de406b92ff0e2a1c443a892cd047a4b9c15282a3051608fc7928e631d7a095c26e837500ad0256047802500860c9c19180950aa61c4c1d08be2812b00cc001808f0ac203d479140678106023c012803d0066000c02184bb0ac20a9c7918067012a1a5419383231e4a299404c8a9880cf0a9c041808f004a010c01e80330ac2019c56485f3064e0c8c7928a6301322a5a033c561007a023c0418085054e00cc0568a7b0b56019c22d8aba810b0db401ec561007a1554047808301a6010c04282f31d9d021607d803d010a034c04785610aaa020c788833b067215842aa800b0032023c00480f7013e004c357931f0bd62984a9a8a6281f700f404280d30086023c2b0855501063c44457800506760ce4005809f1cc60a8c73f409f8602118c20a8047086a21b44258c17013d03de0048f23022203d634c8f1c81a70a04047803d0aaa158400580831e22105c1db808f001215847918f111cfe1e94777857f079a391478e8f07007651d205fc4150c9d021601e8555017e034c041c083010a0062069c08f0ac2034c20b8f1081a7166c1798042817f023c01e85550ac202fc042800508c63c4420b8415019e505c2cd81370c4e48f41bc40bf807a155400c808300321584005808f03e600240028f231e220cec20b93a91e3a1a6453d8ac501f62b22048ca511406293436692e4807b15840848553017e042c01e81090aa6024439e81eb09821af42d385ab10de1fb43f98a130fb2055c04181050cc657841b28b6501a6102449d839310262db2048c1090aa615843ef8b71149a16ac04181e9275a03dcafa86b30dbe1c543888c550f564b343ec8391071e4b9c1a8850d06ca0e6c20b8415076e0facad4880924aa51644098091189100f60058109021600240cf81a7021e1f7c5b88a4d2bea03d404186990e2a1c4462a87ab259a1abc1c785e706ca083c01e410f891a1264a6a85ab16f202445b6410b94062b6c32a8b2c817f04242a980090ac207cc04780bf1e223c8c20b80cf277a505c2348e450ff210fc78e80d11e4a5174777857305bd04260048c5116ea294406b808303e203dc0ab87f30596130437686ad0cf23134244848d185e0e7c598410788fa240a082c08327c503f603f81e281e7020c07940eb811e3c72008c0111e2503a60f481e70031034620a834d082d033615b92350085032e15a80eb0085032600883e0818b10541d38416817b154c73f40a58ae20afc021409988823f7a04acacb00662b0a00cc9ef13b616ac00c89ed08c24bac4f882e313c6116c03389e8803302544f5801913de1b9c4ed89d913c623ac3f988070c3102564ed809513da026402189ef08c227c4ac88329116a277a04cc09113e6025404c89ec812b27bc04889f313b600644ec93c10fe6201c30c89e2809f4f043f78803258e1fb43be84990cde0c942628ccd08364bec2778042803327bc4f1801913e616241c489f1112a17ac24d89da803302f44f1804f008627bc40c8833003227c42f982f30e15006640f87bf0fea03240e081f3014a278c4f789ed0dce00249f484bf0532) (ReplayFast.packedGroup 6 0x241408089270e008c0228037006a018c03580670b02005a022c281270e02242b0806a8047095c004808900f6023c0228023006e00eeafe80348047095c004807b076e01140448281005208fc171808f000216ac17c805f0b6e3a6401d93450e961d1c386880b00c2097c3af92cd0ea22054011805700be0004014808f00fa005402595bd006a08440198bc2804700a41949310801303bc03d807f00e2010c12b823f05c6017400084610eb600245e1802300be2a84108875f0516188a03fc0430ac201be001805d111208cc0374071808601c4022805d00fe110c119888880ff010c02e807680f700f417f807a80af0acc2cc805680fb023c74c80df002a02e494e407b807a01e6021805d0cbe01de001812280e3017404780dd088601ba024c05d00e21604024406f80ba023c01282a30516394202ec05d087a01bc001805d008a01bc02180ed00bd01be02e804d05020174022808f00fa01bc15682af004e48c406c820d00be015c00a85b70e9206841aa406f80ba10fc243805c80c3035c06d80ba80bf023c03b4057811e015a00fc01900c2007a02ec05f00060172035c06b044a02d2035c08f0ff5017602e800f00be010c047806b0b0200740768317007a19b41ef864680d70174007805f0086023c08982a300af015c119828e80cf023c033405f80ba00c414082af055a0bfc01e82f9001e03bc02f40679de2089487b4063811e100202fc08f0a2a01e43a48789100201048768e99002a037c195830328724ecc051813b21f622aa003c003014a1604003405d80ba000c077806300ba0ac400fc281011e007c10d875700bd018e02e80ef05620186140845100bf00f49d9804e80bb02942c08059000f023c0218295000e0a8c42f40598b02006602782810c1a0062028c58d00b9013e04781068093094c45d4019807a4eca004c001007e006425d80090092014425d800907ce00fc0258049009e095c00085ab097608fc12e87630fea4b94004945d27560e84048812105fe0bf44124055867e0b4a028c2d306161c42027c03f00320004108814b009e0bf4514404f807e0064000804b029628ea00cc03f003216fc000403f80aa000401f82e3009e00dc17f82fd0086016401481770092020c0b58727259a1dc4028943b048a291201fc05500960004024805f14a22b1c622807f028a00fc010405f80be0084041802880bf0ae401b808f003a218c02d804305e22b241938a6280b71bbc306819d2055016601b8ac90dc2006406b8ab911820bf45478211029e1884a1d872f0ef21dcc3bb86bd0b5e1fd4401876104b60164531822d064e022a02cc049036e4ffc55f403f915e00fc02d8be300b22cc4afd80e526ae0b4a02cc0d7066e01240b8805f0e220b4a028ca2b00a22f5202ac45d009f012c25d81090051012e0258049000216ac04b404783e64ef2016c1ab0001004618080330012225400980a90c0a183c5d88427016d000602380370002018453d8011006e11845b98b770dce09a401a4011808e00dc0008a7b05d60bc45a6805500850006023846101de0004016801114ee29d402c804f011e29bc2a98f1c809f018c008c04700c201fc027802105fe0bf40008339005a00dc230845d00ce004437080511abe2d5a008c04316d200443e993bd0f022daa008c04300222b5a033cb49168e2d1436f8d5e809f01840f68001005a011c23080090dde03bc17182eb05e20ae4021833d03a201545a48acf168e013c5a1824b0c1a02ac1ae852280ab011c07788d88023015409280e28003011c23080ef00c2000453b8a750b1a01241d286010d62125435f87f101261dd42f5845114d6004452b849724da07241154011808e000453b846114ea012430086bd05de0ae4a9d804307420c8c536400180c201fc1db804708c2023c20b800100220f142c683c90d222dba023c047007a2d72030c047142611845078049006e2854035802d00ce007403040678932122c4fa87d3141901860238a1308c2283c0248a1100c21ccc2a98a0880c3011c5098461141e01240308067142216e407540679422011c5098461141e1b9c03384c280d7011c5098037142a11845078a110b1a1ac4033c7f3100e54045044063810629ba02cc4990916295c3e98a72808f011c041805900fe29ba030c0831411016631b803d1411011e0238637007a0162023c047009718dc01e8028808f012c02386370aa2023c2b080851e4600f42c68a6f141200b42fc94c316a9011e01980470069012e01992eb05f2012c5bb8a15169a29ec060803480974bac02580310c6e023c2b08f2301ea0092025c6370aaa012a02cca6f16ba282407c8b5880af3ebc7dc82251cc501565b9832715ad012e5ae8551005101260f881ef003100b60248b6114160a6407c8b65003a282c14c807f16c6012420b8b53011e00b2024cb53008f118401e40459e0210fc2c080a4807f016417b82ed151d006e05f902b074e055200ac10321d900362a89310800700fc21f8003001200340688417019e10541fe804b00861104030833906cd00360068047001a000c21f8043023e110400a804b1202031c10388a8802b00241f4884900121abc0248a41186230b4373829900aa00d2006c003001210fc01f8043040a003442482990012047c2208879009200d45208c31185a1b9c02a400d809606bc0d880e70186)) (q (ReplayFast.packedGroup 5 0xc00e8010800700c478080028023016c021400f81aa010a005c28111c90016002906c800f001473f4003811e000c0058005000e000c19d8339001e118417e80831cfe154c0008359007e39a41088bd0801f00f400140078006001c005c0370079001e0028003000e00f42308083004a02f4004c03f0011000e19d8339000e002c001803705020042001c00b006a000c17e833b06720d6432f80148007002c01a80030036011c19d8339000e0a0418080cf04ae57f40dc923d014e52641a94003801600d400280070502000c0dd804d167e06dc19d8301282e57f400782d708f2243471588908017001c1408003003e002c357843d00824ba433b803708c60c04009888f002d002e00380350502000c00f800b0cbe048c00795fc801700d40148023001606148d881148047001483e80651cf9002e002800b20fa01a424c8712803f2cfc0038033006a0a04001801f08c200a4205802303220c9c4fc8a5b0bf22bf2011c00705021184015401f8052007c19389f914b6073c0f6802c803f001484080510cd9006e002841708e900660f68054802f00143448339000e0a041808bb505a23a642db902f1a8e15a40e292e904f2490c189400998a60c9c59540078086023c17f803d000e002401380e7002e0e840114017801e0af2003c043011e0bfc01e80070013546401d400785fe00f401480010b560be4171820f248a009c058853b000e01b4a23874f07464b3496c88351465001e0028029046e003411c4005800a00c402e80090036010c002803101e2007a002c00700320014140801680330064003805d0037160406640198086006c017800708860062017c00700ba032a00dc00700ba0332003c00900860bfc004803d000e006c127804d005d006e01e8561003610f4021805d0691001e00480430112095c02e800701ce588c15e80238c22008a003c0090086022412b8007288e02c2017c02f0b02017404793b300c625a4033892f0e760602017d3b300d5008e19c833b05f2051a00dc08f1d3216dc03a806a80130a040044017802e010a004c05d0012160403b400980de010a003c3b700ba023c004824f0046032c06685eb0b02110c0038281009e014c9c3803d006e4bac335875b0dde006c33d402380460bfc004824f00460a0406783b700ba158401e805f00524e1c19c833b05f20134035802f10aa087429d891b03b6237401a83a3076a0e8c107800100520a0402280490866250c34c80a11a8228ea024c281057a10d40394045882a0322011c07900fd002602e80090046033436580588047010c0048005002f000c0244005811e08c4119800480130edc047825700f6) (ReplayFast.packedGroup 2 0x3001a000401e800b00090006006808f00060ae401b846100020074815885f041e00242d58007006a0c9c4fc801914b5001e0418553000d003604780030022158401e902b000a00e4975800f08c500160148561004200340024011811e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29909 : (runProg 6 (evenMask 217) (s29909,get4 s29909 0) p29909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h84 h86 h88 h94 h96 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,Z7144,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4765 u72 72) u120 120),Z7807,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2024,(R Z5778 u100 100),Z2024,Z2024⟩,⟨Z2992,(R Z6632 u40 40),Z2992,Z2992⟩⟩,⟨⟨Z159,(R Z4030 u72 72),(R (R Z7246 u82 82) u94 94),Z159⟩,⟨Z1288,(R Z4970 u76 76),Z1288,Z1288⟩,⟨(R Z2343 u110 110),Z5992,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),(R Z6762 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4318 u87 87),Z7395,(R u1 Z414 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5152 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2541,Z6159,Z2541,Z2541⟩,⟨Z3326,Z6855,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4574 u100 100),(R Z7694 u94 94),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R Z5522 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6424 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7015,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7168 u110 110),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),(R Z4822 u72 72),(R Z7832 u40 40),(R Z969 u87 87)⟩,⟨(R Z2105 u42 42),Z5806,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6695 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4070 u76 76),(R Z7266 u82 82),(R u65 Z225 65)⟩,⟨Z1304,(R (R Z5017 u76 76) u100 100),Z1304,Z1304⟩,⟨(R Z2371 u42 42),Z6028,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3201,(R Z6782 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z460,(R (R Z4358 u87 87) u120 120),Z7575,Z460⟩,⟨Z1506,(R Z5180 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2575 113),(R Z6200 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R Z6880 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z688,Z4644,(R (R Z7727 u94 94) u110 110),Z688⟩,⟨Z1894,Z5558,Z1894,Z1894⟩,⟨(R u86 Z2798 86),(R Z6495 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3645,(R (R Z7042 u82 82) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R (R Z7191 u82 82) u94 94),(R u1 Z44 1)⟩,⟨Z1037,(R Z4875 u72 72),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5856,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3086,Z6725,Z3086,Z3086⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4111 u76 76) u120 120),(R (R Z7289 u82 82) u110 110),(R Z273 u22 22)⟩,⟨Z1341,(R Z5050 u76 76),Z1341,Z1341⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6075 u40 40),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),(R Z6818 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4418,(R Z7617 u40 40),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5430 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6236,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R (R Z6913 u82 82) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R (R Z7750 u40 40) u110 110),(R u15 Z728 15)⟩,⟨Z1933,(R Z5611 u100 100),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),Z6540,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3688,Z7097,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),(R Z7228 u82 82),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z4917 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5955,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6744 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4154,(R Z7336 u40 40),(R u15 Z318 15)⟩,⟨(R Z1393 u95 95),(R Z5105 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2525 113),Z6120,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6836 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z579,(R Z4474 u100 100),(R (R Z7669 u40 40) u110 110),Z579⟩,⟨(R u106 Z1758 106),(R Z5477 u87 87),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6287,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3540,(R Z6991 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4739 u72 72) u76 76),(R Z7776 u40 40),(R u79 Z753 79)⟩,⟨(R Z1971 u110 110),Z5676,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2952 113),Z6580,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3742,(R Z7120 u94 94),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,Z7149,(R u1 Z9 1)⟩,⟨(R u20 Z878 20),(R (R (R Z4803 u72 72) u87 87) u100 100),Z7815,(R u20 Z878 20)⟩,⟨Z2029,(R (R Z5783 u100 100) u120 120),Z2029,Z2029⟩,⟨(R u106 Z3003 106),(R Z6644 u40 40),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4038 u72 72) u120 120),(R (R Z7250 u40 40) u82 82),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1292,(R Z4977 u76 76),Z1292,Z1292⟩,⟨Z2350,Z6000,Z2350,Z2350⟩,⟨Z3177,Z6767,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4330 u87 87) u100 100),(R Z7443 u94 94),(R u1 Z424 1)⟩,⟨Z1464,(R Z5156 u100 100),Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6168,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,Z6861,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4580 u100 100) u120 120),(R Z7702 u94 94),(R u79 Z660 79)⟩,⟨Z1822,(R Z5545 u100 100),Z1822,Z1822⟩,⟨Z2764,(R Z6452 u94 94),Z2764,Z2764⟩,⟨Z3602,(R Z7021 u40 40),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R Z7175 u82 82),(R u65 Z31 65)⟩,⟨(R u20 Z978 20),(R (R Z4828 u72 72) u100 100),Z7841,(R u20 Z978 20)⟩,⟨(R u106 Z2112 106),(R Z5811 u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),Z6707,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4082 u76 76) u100 100),(R Z7271 u82 82),(R u65 Z233 65)⟩,⟨Z1308,(R Z5023 u76 76),Z1308,Z1308⟩,⟨Z2401,(R Z6036 u82 82),Z2401,Z2401⟩,⟨(R Z3224 u110 110),(R Z6786 u40 40),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4366 u87 87),(R (R Z7584 u94 94) u110 110),(R Z481 u42 42)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5186,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2597 49),(R (R Z6208 u40 40) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z6884 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z693,Z4678,(R Z7731 u94 94),Z693⟩,⟨Z1901,(R Z5574 u120 120),Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R (R Z6507 u40 40) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3652,(R (R Z7046 u40 40) u82 82),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R (R Z7198 u82 82) u110 110),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),(R Z4894 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2203,Z5864,Z2203,Z2203⟩,⟨(R Z3095 u44 44),Z6730,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4120 u76 76),Z7294,(R u86 Z290 86)⟩,⟨Z1363,(R (R Z5055 u76 76) u120 120),Z1363,Z1363⟩,⟨(R u108 Z2497 108),(R Z6087 u110 110),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3248 127),(R Z6822 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4432 u100 100),(R (R Z7636 u40 40) u94 94),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5440 u87 87) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2656 20),Z6255,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3493,Z6920,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),Z4716,(R Z7755 u110 110),(R u15 Z735 15)⟩,⟨Z1943,(R Z5616 u100 100),Z1943,Z1943⟩,⟨Z2912,Z6548,Z2912,Z2912⟩,⟨Z3703,Z7104,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u72 72),(R Z7232 u82 82),(R u65 Z117 65)⟩,⟨Z1247,(R (R Z4952 u76 76) u87 87),Z1247,Z1247⟩,⟨Z2301,Z5960,Z2301,Z2301⟩,⟨Z3124,(R Z6748 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4168,(R Z7345 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1398,Z5111,Z1398,Z1398⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z6840,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4494,(R Z7674 u110 110),(R Z589 u44 44)⟩,⟨Z1783,(R Z5495 u87 87),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6311,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,Z6995,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4745 u72 72) u76 76),Z7784,(R u15 Z760 15)⟩,⟨(R Z1976 u110 110),(R Z5757 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2958 113),Z6592,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3749,(R Z7125 u94 94),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R (R Z7154 u40 40) u110 110),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7820 u40 40),(R u20 Z922 20)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R Z5787 u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u106 Z3010 106),(R Z6659 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R Z4046 u72 72),(R Z7256 u82 82),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1296,(R Z4989 u76 76),Z1296,Z1296⟩,⟨Z2357,Z6008,Z2357,Z2357⟩,⟨Z3193,(R Z6772 u40 40),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z440 65),(R Z4338 u87 87),(R Z7449 u110 110),(R u65 Z440 65)⟩,⟨Z1491,Z5161,Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R Z6176 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z6866 u40 40),Z3392,Z3392⟩⟩,⟨⟨Z677,Z4604,(R Z7710 u94 94),Z677⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5549 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2775 u22 22),Z6464,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3620,(R Z7032 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7180 u82 82),(R u1 Z36 1)⟩,⟨(R u20 Z985 20),(R (R Z4859 u72 72) u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5815 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6714 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,(R Z4092 u76 76),(R (R Z7276 u40 40) u82 82),Z244⟩,⟨Z1324,(R Z5027 u76 76),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6056,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6792,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4384 u100 100),Z7589,(R Z485 u42 42)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5190 u120 120),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2621 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩,⟨⟨Z708,Z4686,Z7739,Z708⟩,⟨Z1920,Z5579,Z1920,Z1920⟩,⟨(R u63 Z2826 63),(R Z6521 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,(R Z7051 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3884,(R Z7217 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4901 u72 72) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2212 u44 44),(R Z5869 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z6735,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z295 u72 72),Z4138,Z7304,(R Z295 u72 72)⟩,⟨Z1370,(R (R Z5092 u87 87) u100 100),Z1370,Z1370⟩,⟨(R u49 Z2510 49),Z6096,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z6827,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,(R Z7642 u94 94),(R u79 Z550 79)⟩,⟨Z1712,(R Z5450 u87 87),Z1712,Z1712⟩,⟨(R u20 Z2665 20),(R Z6267 u40 40),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3510,(R Z6960 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z742 79),(R Z4724 u120 120),(R Z7764 u110 110),(R u79 Z742 79)⟩,⟨Z1954,(R Z5647 u120 120),Z1954,Z1954⟩,⟨(R u49 Z2927 49),Z6560,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3719,Z7109,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4002 u72 72),(R Z7237 u82 82),(R u65 Z128 65)⟩,⟨Z1260,(R (R Z4957 u76 76) u87 87),Z1260,Z1260⟩,⟨Z2313,Z5967,Z2313,Z2313⟩,⟨(R u63 Z3138 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4176,(R Z7352 u94 94),(R Z375 u40 40)⟩,⟨(R u20 Z1408 20),(R Z5117 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2533 113),Z6139,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6846,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4502 u120 120),(R Z7684 u110 110),(R u15 Z621 15)⟩,⟨Z1788,(R Z5504 u87 87),Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R Z6335 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7000,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4749 u72 72) u76 76),Z7795,(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5762 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2976,Z6607,Z2976,Z2976⟩,⟨Z3760,(R Z7130 u40 40),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R Z7159 u110 110),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4816 u72 72) u100 100),(R (R Z7828 u40 40) u110 110),(R (R Z964 u84 84) u87 87)⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6668,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4062 u76 76) u87 87),(R (R Z7261 u82 82) u110 110),(R u1 Z206 1)⟩,⟨Z1300,(R Z5000 u76 76),Z1300,Z1300⟩,⟨Z2364,Z6020,Z2364,Z2364⟩,⟨Z3197,Z6777,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),(R Z4350 u87 87),(R Z7472 u40 40),(R u65 Z449 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5166,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2569 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,Z6871,Z3397,Z3397⟩⟩,⟨⟨Z684,Z4620,(R (R Z7717 u40 40) u94 94),Z684⟩,⟨Z1880,Z5554,Z1880,Z1880⟩,⟨(R Z2779 u22 22),Z6484,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3639,Z7036,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R Z7185 u82 82),(R u1 Z40 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R (R Z4865 u72 72) u100 100) u120 120),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u106 Z2171 106),Z5828,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3073,Z6721,Z3073,Z3073⟩⟩,⟨⟨Z269,(R Z4104 u76 76),(R Z7281 u82 82),Z269⟩,⟨(R Z1337 u94 94),(R (R Z5044 u76 76) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6809,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4410 u120 120),Z7596,(R u106 Z504 106)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5421 u87 87) u100 100),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2632 113),(R Z6227 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z6907 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4698 u120 120),Z7745,(R (R Z721 u94 94) u110 110)⟩,⟨Z1929,(R Z5584 u120 120),Z1929,Z1929⟩,⟨Z2860,(R Z6532 u94 94),Z2860,Z2860⟩,⟨Z3670,Z7065,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R (R Z7223 u82 82) u110 110),(R u1 Z92 1)⟩,⟨Z1142,(R Z4907 u76 76),Z1142,Z1142⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨(R u108 Z3109 108),Z6739,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4149 u100 100),Z7324,(R u15 Z309 15)⟩,⟨(R Z1388 u95 95),(R (R Z5099 u87 87) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2518 49),Z6107,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z6831 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4462,Z7649,(R u79 Z557 79)⟩,⟨(R Z1736 u42 42),(R (R Z5469 u87 87) u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6279 u110 110),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3524,(R (R Z6985 u40 40) u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4733 u72 72) u76 76),Z7768,(R u79 Z747 79)⟩,⟨Z1962,(R Z5663 u100 100),Z1962,Z1962⟩,⟨(R u113 Z2940 113),Z6572,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,Z7116,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u72 72),(R (R (R Z7241 u40 40) u82 82) u94 94),Z141⟩,⟨Z1283,(R (R Z4964 u76 76) u87 87),Z1283,Z1283⟩,⟨Z2339,Z5980,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R Z6757 u40 40) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4184,Z7361,(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 Z1421 96),(R Z5128 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2537 113),Z6147,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,Z6850,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R Z4556 u100 100),(R Z7689 u94 94),(R u79 Z645 79)⟩,⟨Z1809,(R Z5508 u87 87),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6404,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z7010,Z3578,Z3578⟩⟩,⟨⟨Z811,(R (R Z4758 u72 72) u100 100),(R Z7801 u40 40),Z811⟩,⟨Z2007,(R Z5767 u100 100),Z2007,Z2007⟩,⟨(R Z2988 u42 42),Z6620,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3765,Z7136,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R Z7145 u40 40),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4766 u72 72),(R Z7812 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2025,(R Z5779 u100 100),Z2025,Z2025⟩,⟨(R u106 Z2994 106),(R (R Z6639 u40 40) u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u20 Z160 20),(R Z4032 u72 72),(R (R Z7247 u82 82) u94 94),(R u20 Z160 20)⟩,⟨Z1289,(R Z4974 u76 76),Z1289,Z1289⟩,⟨(R Z2344 u110 110),Z5995,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6763 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4320 u87 87),Z7396,(R u1 Z415 1)⟩,⟨Z1447,(R Z5153 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6160,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z6857,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R Z4576 u100 100),(R Z7695 u94 94),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),Z5530,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z6440,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R (R Z7018 u40 40) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,Z7170,(R u65 Z28 65)⟩,⟨(R u20 Z972 20),(R (R Z4823 u72 72) u120 120),(R Z7837 u110 110),(R u20 Z972 20)⟩,⟨(R Z2107 u42 42),Z5807,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6700 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4072 u76 76),(R (R Z7268 u82 82) u110 110),(R u65 Z226 65)⟩,⟨Z1305,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1305,Z1305⟩,⟨Z2372,Z6031,Z2372,Z2372⟩,⟨Z3203,Z6783,Z3203,Z3203⟩⟩,⟨⟨Z470,(R (R Z4360 u87 87) u120 120),Z7577,Z470⟩,⟨Z1507,Z5182,Z1507,Z1507⟩,⟨(R Z2593 u82 82),(R Z6203 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,Z6881,Z3418,Z3418⟩⟩,⟨⟨Z689,Z4648,(R (R Z7728 u94 94) u110 110),Z689⟩,⟨Z1896,Z5561,Z1896,Z1896⟩,⟨(R u86 Z2799 86),(R Z6496 u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3647,(R Z7043 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7194 u82 82),(R u1 Z45 1)⟩,⟨Z1038,(R Z4889 u72 72),Z1038,Z1038⟩,⟨(R u106 Z2182 106),Z5859,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3092 u44 44),(R Z6727 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4112 u76 76) u120 120),(R Z7290 u82 82),(R u86 Z281 86)⟩,⟨Z1343,(R Z5052 u76 76),Z1343,Z1343⟩,⟨(R Z2477 u44 44),(R Z6076 u40 40),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),Z6819,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4420,(R Z7627 u110 110),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5431 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6243,Z2645,Z2645⟩,⟨Z3467,(R Z6914 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),(R Z4710 u120 120),(R Z7751 u40 40),(R u15 Z730 15)⟩,⟨Z1934,(R Z5613 u100 100),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6543 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3697,Z7098,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z113,(R Z3980 u72 72),(R Z7229 u82 82),Z113⟩,⟨Z1235,(R (R Z4918 u76 76) u120 120),Z1235,Z1235⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5956,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3115,Z6745,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z320 15),Z4156,Z7340,(R u15 Z320 15)⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z6124,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z6837 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z586,Z4480,(R Z7670 u40 40),Z586⟩,⟨(R Z1761 u100 100),(R (R Z5478 u87 87) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6288,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3542,Z6992,Z3542,Z3542⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4741 u72 72) u76 76) u100 100),(R (R Z7778 u40 40) u110 110),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1972 u110 110),(R Z5705 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2953 113),(R Z6587 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3745,(R (R Z7121 u40 40) u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,Z7150,(R u1 Z12 1)⟩,⟨(R u20 Z879 20),(R (R Z4804 u72 72) u87 87),Z7816,(R u20 Z879 20)⟩,⟨Z2058,(R Z5784 u100 100),Z2058,Z2058⟩,⟨(R u106 Z3005 106),(R Z6647 u40 40),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4040 u72 72) u120 120),(R (R Z7253 u82 82) u110 110),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1293,(R Z4978 u76 76),Z1293,Z1293⟩,⟨Z2351,(R Z6003 u40 40),Z2351,Z2351⟩,⟨Z3189,(R Z6768 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4332 u87 87) u100 100),Z7444,(R u1 Z426 1)⟩,⟨Z1465,Z5157,Z1465,Z1465⟩,⟨(R u49 Z2546 49),(R Z6171 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z6862,Z3375,Z3375⟩⟩,⟨⟨Z669,(R Z4584 u100 100),(R (R Z7705 u40 40) u94 94),Z669⟩,⟨Z1828,(R Z5546 u100 100),Z1828,Z1828⟩,⟨Z2765,Z6455,Z2765,Z2765⟩,⟨Z3603,(R Z7023 u110 110),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R Z7176 u82 82),(R u65 Z32 65)⟩,⟨(R u20 Z979 20),(R (R Z4835 u72 72) u120 120),(R Z7849 u110 110),(R u20 Z979 20)⟩,⟨(R u106 Z2115 106),Z5812,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),Z6708,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4084 u76 76) u100 100),(R (R Z7272 u40 40) u82 82),(R u65 Z237 65)⟩,⟨Z1311,(R Z5024 u76 76),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6789 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4368 u87 87),(R Z7585 u94 94),(R Z482 u42 42)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5187 u120 120),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2598 49),(R Z6211 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z6889,Z3436,Z3436⟩⟩,⟨⟨Z694,Z4680,Z7733,Z694⟩,⟨Z1911,Z5575,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R Z6508 u40 40) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R Z7047 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7199 u82 82),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),(R Z4897 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨(R Z3096 u44 44),(R Z6731 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z291,(R Z4130 u87 87),(R Z7296 u94 94),Z291⟩,⟨Z1364,(R Z5056 u76 76),Z1364,Z1364⟩,⟨(R u108 Z2498 108),Z6091,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3249 127),Z6823,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4434,(R (R Z7639 u94 94) u110 110),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5441 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2657 20),Z6256,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3495,(R Z6921 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z737 15),Z4718,Z7756,(R u15 Z737 15)⟩,⟨Z1944,Z5621,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R Z6555 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,Z7106,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u72 72),(R (R Z7234 u82 82) u110 110),(R u65 Z118 65)⟩,⟨Z1248,(R (R Z4953 u76 76) u87 87),Z1248,Z1248⟩,⟨Z2303,(R Z5961 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3125 63),(R Z6749 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z354,Z4169,(R (R Z7349 u94 94) u110 110),Z354⟩,⟨(R u20 Z1402 20),(R Z5112 u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6841 u40 40),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4496,Z7675,(R Z590 u44 44)⟩,⟨Z1785,(R Z5499 u87 87),Z1785,Z1785⟩,⟨(R u49 Z2712 49),Z6312,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3559,(R Z6997 u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4746 u72 72) u76 76),(R Z7791 u110 110),(R u15 Z762 15)⟩,⟨Z1977,(R (R Z5758 u100 100) u120 120),Z1977,Z1977⟩,⟨Z2965,Z6595,Z2965,Z2965⟩,⟨Z3756,(R Z7127 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7155 u40 40),(R u65 Z20 65)⟩,⟨(R u20 Z923 20),(R (R Z4811 u72 72) u87 87),(R Z7821 u40 40),(R u20 Z923 20)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5788 u100 100),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3013,Z6663,Z3013,Z3013⟩⟩,⟨⟨Z194,(R Z4048 u72 72),(R Z7257 u82 82),Z194⟩,⟨Z1297,(R Z4990 u76 76),Z1297,Z1297⟩,⟨Z2358,(R Z6013 u110 110),Z2358,Z2358⟩,⟨Z3194,Z6773,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),(R Z4340 u87 87),Z7450,(R u65 Z441 65)⟩,⟨Z1492,(R Z5162 u120 120),Z1492,Z1492⟩,⟨(R u49 Z2550 49),(R Z6184 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,(R Z6867 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z678,Z4606,(R (R (R Z7714 u40 40) u94 94) u110 110),Z678⟩,⟨Z1871,(R Z5550 u100 100),Z1871,Z1871⟩,⟨(R Z2776 u22 22),(R Z6468 u40 40),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3632,(R Z7033 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R (R Z7181 u40 40) u82 82),(R u1 Z37 1)⟩,⟨(R u20 Z986 20),(R (R Z4860 u72 72) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5824,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3063 127),Z6715,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R Z4098 u76 76),(R (R Z7277 u40 40) u82 82),Z247⟩,⟨Z1330,(R Z5028 u76 76),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6059 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),Z6806,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4398,(R Z7590 u40 40),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5191 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z6901 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z718 u94 94),Z4688,Z7740,(R Z718 u94 94)⟩,⟨Z1922,(R Z5581 u120 120),Z1922,Z1922⟩,⟨(R u127 Z2846 127),(R Z6524 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7052 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7218 u82 82),Z88⟩,⟨(R u86 Z1112 86),(R (R Z4902 u72 72) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2214 u44 44),(R Z5870 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),Z6736,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z300,Z4140,Z7306,Z300⟩,⟨Z1371,(R Z5093 u87 87),Z1371,Z1371⟩,⟨(R u49 Z2511 49),Z6100,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z6828,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,Z7643,(R u79 Z551 79)⟩,⟨(R Z1733 u42 42),(R (R Z5464 u87 87) u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u20 Z2666 20),(R Z6268 u40 40),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3512,(R Z6975 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z743 79),(R Z4726 u120 120),(R Z7765 u110 110),(R u79 Z743 79)⟩,⟨Z1956,(R Z5650 u120 120),Z1956,Z1956⟩,⟨(R u49 Z2929 49),Z6563,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3721,(R Z7111 u40 40),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4010 u72 72) u100 100),(R (R Z7238 u82 82) u94 94),(R u65 Z129 65)⟩,⟨Z1262,(R (R Z4961 u76 76) u87 87),Z1262,Z1262⟩,⟨Z2315,Z5968,Z2315,Z2315⟩,⟨(R u63 Z3140 63),(R Z6754 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4178 u120 120),(R Z7355 u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1409 20),Z5118,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6847,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z4506,Z7686,(R u15 Z622 15)⟩,⟨Z1789,(R Z5505 u87 87),Z1789,Z1789⟩,⟨Z2724,Z6340,Z2724,Z2724⟩,⟨Z3574,(R Z7005 u110 110),Z3574,Z3574⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4750 u72 72) u76 76),(R Z7797 u40 40),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2002 u40 40),(R Z5763 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,Z6608,Z2978,Z2978⟩,⟨Z3761,(R Z7133 u110 110),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,Z7160,(R u65 Z24 65)⟩,⟨(R (R Z965 u84 84) u87 87),(R Z4817 u72 72),(R (R Z7829 u40 40) u110 110),(R (R Z965 u84 84) u87 87)⟩,⟨Z2095,Z5802,Z2095,Z2095⟩,⟨(R u63 Z3031 63),Z6672,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4064 u76 76) u87 87),(R Z7262 u82 82),(R u1 Z212 1)⟩,⟨Z1301,(R (R Z5012 u76 76) u100 100),Z1301,Z1301⟩,⟨Z2368,Z6023,Z2368,Z2368⟩,⟨Z3198,Z6778,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R Z4352 u87 87),Z7487,(R u65 Z450 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5167,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2570 113),(R Z6195 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,Z6872,Z3399,Z3399⟩⟩,⟨⟨Z685,Z4628,(R (R Z7719 u94 94) u110 110),Z685⟩,⟨Z1885,Z5555,Z1885,Z1885⟩,⟨(R u86 Z2788 86),Z6488,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3641,(R Z7038 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7186 u82 82),(R u1 Z41 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4866 u72 72) u100 100),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u106 Z2172 106),Z5831,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3075,Z6722,Z3075,Z3075⟩⟩,⟨⟨(R Z270 u22 22),(R Z4106 u76 76),(R Z7282 u82 82),(R Z270 u22 22)⟩,⟨(R Z1338 u82 82),(R Z5046 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2454,Z6067,Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R Z6814 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4412 u120 120),Z7602,(R u106 Z505 106)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5427 u87 87),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2633 113),(R Z6228 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z6909 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4700 u120 120),Z7746,(R (R Z722 u94 94) u110 110)⟩,⟨Z1930,(R Z5585 u120 120),Z1930,Z1930⟩,⟨Z2870,Z6535,Z2870,Z2870⟩,⟨Z3680,Z7079,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3959,(R Z7224 u82 82),(R u1 Z100 1)⟩,⟨(R Z1150 u24 24),(R (R Z4911 u76 76) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5890,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3111 108),Z6740,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4150 u100 100),Z7329,(R u15 Z314 15)⟩,⟨(R Z1389 u95 95),(R Z5100 u87 87),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2520 49),Z6108,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6832 u40 40) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4464,Z7657,(R Z562 u76 76)⟩,⟨(R Z1737 u42 42),(R (R (R Z5470 u87 87) u100 100) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6280 u110 110),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3525,(R (R Z6988 u94 94) u110 110),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4736 u72 72) u76 76) u87 87),(R Z7772 u110 110),(R u79 Z748 79)⟩,⟨Z1963,(R Z5667 u100 100),Z1963,Z1963⟩,⟨(R u113 Z2943 113),(R Z6575 u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3737,Z7117,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z146,(R Z4020 u72 72),(R (R Z7242 u82 82) u94 94),Z146⟩,⟨Z1285,(R (R Z4965 u76 76) u87 87),Z1285,Z1285⟩,⟨Z2340,Z5984,Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R Z6758 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4188,(R Z7380 u40 40),Z406⟩,⟨Z1424,(R Z5148 u100 100),Z1424,Z1424⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z6852 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),(R Z4560 u100 100),(R (R Z7690 u40 40) u94 94),(R u79 Z646 79)⟩,⟨Z1810,(R Z5511 u100 100),Z1810,Z1810⟩,⟨(R u113 Z2733 113),(R Z6408 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R Z7012 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4759 u72 72),(R Z7802 u40 40),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2009,(R Z5774 u100 100),Z2009,Z2009⟩,⟨(R Z2989 u42 42),Z6623,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3769,Z7137,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,Z7146,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4767 u72 72),(R Z7813 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2027,(R (R Z5780 u100 100) u120 120),Z2027,Z2027⟩,⟨(R u106 Z2997 106),(R (R Z6640 u40 40) u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u20 Z161 20),(R Z4034 u72 72),(R Z7248 u82 82),(R u20 Z161 20)⟩,⟨Z1290,(R Z4975 u76 76),Z1290,Z1290⟩,⟨(R Z2345 u110 110),Z5996,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),Z6764,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4322 u87 87),(R Z7434 u94 94),(R u1 Z421 1)⟩,⟨Z1452,(R (R Z5154 u100 100) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6163,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3342,(R Z6859 u110 110),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4577 u100 100) u120 120),(R Z7696 u94 94),(R u79 Z658 79)⟩,⟨Z1817,(R Z5542 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6448,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R Z7019 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3845,Z7171,(R u65 Z29 65)⟩,⟨(R u20 Z973 20),(R Z4824 u72 72),(R Z7839 u110 110),(R u20 Z973 20)⟩,⟨(R Z2108 u42 42),(R Z5808 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z6703,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4074 u76 76),(R Z7269 u82 82),(R u65 Z227 65)⟩,⟨Z1306,(R (R Z5019 u76 76) u100 100),Z1306,Z1306⟩,⟨(R Z2373 u42 42),Z6032,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3208,Z6784,Z3208,Z3208⟩⟩,⟨⟨Z471,(R Z4362 u87 87),(R Z7578 u94 94),Z471⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨Z2594,(R Z6204 u82 82),Z2594,Z2594⟩,⟨Z3420,Z6882,Z3420,Z3420⟩⟩,⟨⟨Z690,Z4674,(R (R Z7729 u94 94) u110 110),Z690⟩,⟨Z1897,Z5564,Z1897,Z1897⟩,⟨(R Z2800 u120 120),(R Z6500 u94 94),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3649,(R Z7044 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R (R Z7195 u40 40) u82 82),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z4891 u72 72) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5860 u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3093,Z6728,Z3093,Z3093⟩⟩,⟨⟨Z282,(R Z4114 u76 76),(R Z7291 u82 82),Z282⟩,⟨Z1357,(R Z5053 u76 76),Z1357,Z1357⟩,⟨(R Z2478 u40 40),Z6079,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3245 63),Z6820,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,(R Z7629 u110 110),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5437 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6244,Z2647,Z2647⟩,⟨Z3488,(R Z6915 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R Z7752 u40 40),(R u15 Z731 15)⟩,⟨Z1941,(R (R Z5614 u100 100) u120 120),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6544 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3699,(R Z7100 u40 40),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3990 u72 72) u87 87),(R Z7230 u82 82),(R u65 Z115 65)⟩,⟨Z1236,(R Z4919 u76 76),Z1236,Z1236⟩,⟨Z2295,Z5957,Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z6746,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4160,Z7342,(R u79 Z341 79)⟩,⟨(R u20 Z1396 20),Z5109,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2527 113),(R Z6125 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z6838 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4490,(R Z7671 u40 40),(R Z587 u44 44)⟩,⟨Z1765,(R Z5479 u87 87),Z1765,Z1765⟩,⟨Z2700,Z6292,Z2700,Z2700⟩,⟨Z3543,Z6993,Z3543,Z3543⟩⟩,⟨⟨Z758,(R (R Z4742 u72 72) u76 76),(R Z7779 u40 40),Z758⟩,⟨(R Z1974 u110 110),(R Z5755 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2955 113),(R Z6588 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3746,(R Z7122 u94 94),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,Z7151,(R u1 Z15 1)⟩,⟨(R Z889 u22 22),(R (R Z4808 u72 72) u87 87),Z7817,(R Z889 u22 22)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5785 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u106 Z3007 106),(R Z6648 u40 40),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4042 u72 72),(R Z7254 u82 82),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1294,(R (R Z4981 u76 76) u100 100),Z1294,Z1294⟩,⟨Z2352,(R Z6004 u40 40),Z2352,Z2352⟩,⟨Z3190,Z6769,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z434 65),(R Z4334 u87 87),Z7445,(R u65 Z434 65)⟩,⟨Z1470,Z5159,Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6172 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z6863 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z671,(R Z4586 u100 100),(R (R Z7708 u94 94) u110 110),Z671⟩,⟨Z1834,(R Z5547 u100 100),Z1834,Z1834⟩,⟨Z2767,Z6456,Z2767,Z2767⟩,⟨Z3604,Z7024,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7177 u82 82) u94 94),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),(R Z4837 u72 72),(R Z7850 u110 110),(R u20 Z980 20)⟩,⟨(R u106 Z2116 106),Z5813,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4086 u76 76),(R (R (R Z7274 u40 40) u82 82) u110 110),(R u65 Z238 65)⟩,⟨Z1317,(R Z5025 u76 76),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6043,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3227 u94 94) u110 110),Z6790,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R Z483 u42 42),Z4370,(R Z7587 u94 94),(R Z483 u42 42)⟩,⟨(R (R Z1524 u22 22) u32 32),Z5188,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u49 Z2610 49),(R Z6212 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z6891,Z3437,Z3437⟩⟩,⟨⟨Z695,(R Z4682 u120 120),(R Z7734 u40 40),Z695⟩,⟨Z1918,Z5576,Z1918,Z1918⟩,⟨(R u63 Z2820 63),(R Z6512 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3660,(R (R Z7049 u82 82) u110 110),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7215 u82 82),(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),(R Z4899 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2210 u44 44),(R Z5866 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3097 u44 44),Z6732,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4132 u87 87),Z7297,(R u86 Z292 86)⟩,⟨Z1366,(R Z5088 u87 87),Z1366,Z1366⟩,⟨(R Z2504 u110 110),Z6092,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3250 127),(R Z6825 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4450,(R Z7640 u94 94),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5442 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2662 20),Z6260,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3496,Z6929,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z739 15),Z4720,Z7758,(R u15 Z739 15)⟩,⟨Z1951,Z5627,Z1951,Z1951⟩,⟨(R u49 Z2921 49),(R Z6556 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,(R Z7107 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u72 72),(R Z7235 u82 82),(R u65 Z126 65)⟩,⟨Z1257,(R (R Z4954 u76 76) u87 87),Z1257,Z1257⟩,⟨Z2304,(R Z5963 u82 82),Z2304,Z2304⟩,⟨(R u63 Z3127 63),(R Z6751 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,Z4172,(R Z7350 u94 94),Z364⟩,⟨(R u20 Z1403 20),Z5113,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2531 113),Z6135,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6844 u110 110),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4498,(R Z7682 u110 110),(R Z591 u44 44)⟩,⟨Z1786,(R Z5501 u87 87),Z1786,Z1786⟩,⟨(R u49 Z2713 49),(R Z6323 u40 40),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3561,Z6998,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4747 u72 72) u76 76),(R Z7793 u110 110),(R u15 Z763 15)⟩,⟨Z1989,(R Z5759 u100 100),Z1989,Z1989⟩,⟨Z2966,Z6600,Z2966,Z2966⟩,⟨Z3758,Z7128,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7156 u40 40),(R u65 Z21 65)⟩,⟨Z936,(R (R Z4812 u72 72) u87 87),(R Z7822 u40 40),Z936⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5790,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u63 Z3023 63),Z6664,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4050 u76 76),(R (R Z7258 u40 40) u82 82),(R u1 Z200 1)⟩,⟨Z1298,(R (R Z4992 u76 76) u100 100),Z1298,Z1298⟩,⟨Z2362,(R Z6015 u110 110),Z2362,Z2362⟩,⟨Z3195,(R Z6775 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R Z4346 u87 87),Z7452,(R u65 Z446 65)⟩,⟨Z1493,Z5163,Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z6188 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3394,(R Z6868 u40 40),Z3394,Z3394⟩⟩,⟨⟨Z679,(R Z4612 u120 120),(R (R Z7715 u40 40) u94 94),Z679⟩,⟨Z1873,Z5551,Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z6472,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3635,Z7034,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7182 u82 82),(R u1 Z38 1)⟩,⟨(R u20 Z990 20),(R (R Z4862 u72 72) u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5825 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3068,Z6719,Z3068,Z3068⟩⟩,⟨⟨Z258,(R Z4100 u76 76),(R (R Z7279 u82 82) u110 110),Z258⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5031 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6060 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6807 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4402,(R Z7593 u110 110),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6223 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,(R Z6905 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R Z719 u110 110),Z4692,(R Z7741 u40 40),(R Z719 u110 110)⟩,⟨Z1923,Z5582,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6527 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,Z7056,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R (R Z7220 u40 40) u82 82),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4903 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 Z2217 108),Z5871,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R Z6737 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z305 15),Z4142,(R Z7321 u94 94),(R u15 Z305 15)⟩,⟨Z1375,(R Z5094 u87 87),Z1375,Z1375⟩,⟨(R u49 Z2514 49),(R Z6103 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6829 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4458 u120 120),(R Z7645 u40 40),(R u79 Z555 79)⟩,⟨(R Z1734 u42 42),(R (R Z5465 u87 87) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u20 Z2667 20),Z6271,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3517,Z6979,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R Z4728 u120 120),Z7766,(R u79 Z744 79)⟩,⟨Z1957,(R Z5651 u120 120),Z1957,Z1957⟩,⟨(R u49 Z2930 49),Z6564,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3722,(R Z7114 u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u72 72) u100 100),(R (R Z7239 u82 82) u94 94),(R u65 Z130 65)⟩,⟨Z1268,(R (R Z4962 u76 76) u87 87),Z1268,Z1268⟩,⟨Z2318,Z5972,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6755 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4180 u120 120),Z7359,(R (R Z377 u24 24) u40 40)⟩,⟨Z1410,(R Z5124 u120 120),Z1410,Z1410⟩,⟨(R u113 Z2535 113),(R Z6143 u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4508,Z7687,(R u15 Z634 15)⟩,⟨Z1791,(R (R Z5506 u87 87) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6343,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7006,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4753 u72 72) u87 87),(R (R Z7799 u40 40) u110 110),(R u79 Z788 79)⟩,⟨Z2004,(R Z5764 u100 100),Z2004,Z2004⟩,⟨(R Z2986 u42 42),(R Z6615 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3762,Z7134,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7161,(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4818 u72 72),(R Z7830 u40 40),(R (R Z966 u84 84) u87 87)⟩,⟨Z2096,Z5803,Z2096,Z2096⟩,⟨(R u63 Z3035 63),(R Z6691 u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4066 u76 76),(R Z7264 u82 82),(R u1 Z213 1)⟩,⟨Z1302,(R (R Z5013 u76 76) u100 100),Z1302,Z1302⟩,⟨(R Z2369 u42 42),Z6024,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3199,Z6780,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z452 65),(R Z4354 u87 87),(R Z7567 u94 94),(R u65 Z452 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5169 u120 120),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2572 113),(R Z6196 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,(R Z6878 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z686,Z4632,(R Z7720 u94 94),Z686⟩,⟨Z1892,(R Z5556 u120 120),Z1892,Z1892⟩,⟨(R u86 Z2789 86),Z6491,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3642,(R Z7040 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7187 u82 82),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4867 u72 72) u100 100),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5853,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3082,Z6723,Z3082,Z3082⟩⟩,⟨⟨(R Z271 u22 22),(R Z4108 u76 76),(R (R Z7287 u82 82) u110 110),(R Z271 u22 22)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5047 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2470,Z6068,Z2470,Z2470⟩,⟨(R u63 Z3238 63),Z6815,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4413,Z7604,(R Z506 u76 76)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5428 u87 87) u120 120),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2634 113),(R Z6231 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R (R Z6910 u40 40) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4702,Z7747,(R (R Z723 u94 94) u110 110)⟩,⟨Z1931,Z5586,Z1931,Z1931⟩,⟨(R Z2880 u40 40),Z6536,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3683,Z7095,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3974 u72 72) u76 76),(R Z7226 u82 82),(R u1 Z101 1)⟩,⟨(R Z1151 u24 24),(R Z4912 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5922,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3112,(R Z6741 u40 40),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z315 15),(R Z4151 u100 100),Z7331,(R u15 Z315 15)⟩,⟨(R Z1390 u95 95),(R Z5101 u87 87),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2522 49),Z6112,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),(R Z6833 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z567,Z4466,(R Z7660 u40 40),Z567⟩,⟨(R u106 Z1755 106),(R (R Z5471 u87 87) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6283,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3536,(R Z6989 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4737 u72 72) u76 76),Z7773,(R u79 Z750 79)⟩,⟨Z1966,(R (R Z5669 u100 100) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2946 113),(R Z6576 u40 40),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3739,(R Z7118 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z150,(R Z4026 u72 72),(R (R (R Z7244 u82 82) u94 94) u110 110),Z150⟩,⟨Z1286,(R Z4966 u76 76),Z1286,Z1286⟩,⟨Z2341,(R Z5988 u94 94),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4314 u87 87),(R Z7392 u110 110),(R u1 Z408 1)⟩,⟨(R u96 Z1427 96),(R Z5149 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2539 113),(R Z6155 u110 110),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z6853,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4568 u100 100),(R Z7691 u94 94),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z5517,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),Z6412,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7013,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4763 u72 72),(R Z7804 u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,(R Z5775 u100 100),Z2010,Z2010⟩,⟨(R Z2990 u42 42),Z6628,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3771,(R Z7141 u110 110),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3808,(R Z7148 u110 110),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4799 u72 72) u87 87),(R Z7814 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2028,(R Z5782 u100 100),Z2028,Z2028⟩,⟨(R u106 Z3001 106),(R Z6643 u40 40),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4036 u72 72),(R Z7249 u82 82),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1291,(R (R Z4976 u76 76) u120 120),Z1291,Z1291⟩,⟨Z2347,Z5999,Z2347,Z2347⟩,⟨Z3175,Z6766,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z423 1),(R Z4324 u87 87),(R Z7441 u94 94),(R u1 Z423 1)⟩,⟨Z1455,(R Z5155 u100 100),Z1455,Z1455⟩,⟨(R u49 Z2544 49),Z6164,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3345,Z6860,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4579 u100 100) u120 120),(R (R Z7698 u40 40) u94 94),(R u79 Z659 79)⟩,⟨Z1821,(R Z5543 u100 100),Z1821,Z1821⟩,⟨Z2753,(R Z6451 u94 94),Z2753,Z2753⟩,⟨Z3598,(R Z7020 u40 40),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R Z7173 u82 82),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R Z4825 u72 72),Z7840,(R u20 Z974 20)⟩,⟨(R u106 Z2110 106),Z5810,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),Z6704,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4076 u76 76),(R Z7270 u82 82),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5020 u76 76) u100 100),Z1307,Z1307⟩,⟨(R Z2374 u42 42),(R Z6035 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3214,Z6785,Z3214,Z3214⟩⟩,⟨⟨Z473,(R Z4364 u87 87),(R (R Z7581 u40 40) u94 94),Z473⟩,⟨Z1519,(R Z5184 u120 120),Z1519,Z1519⟩,⟨(R u49 Z2596 49),(R (R Z6207 u40 40) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,Z6883,Z3432,Z3432⟩⟩,⟨⟨Z691,Z4676,(R Z7730 u94 94),Z691⟩,⟨Z1899,Z5573,Z1899,Z1899⟩,⟨Z2806,(R Z6503 u94 94),Z2806,Z2806⟩,⟨Z3651,(R Z7045 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R Z7196 u82 82),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R Z4893 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z5863 u120 120),Z2189,Z2189⟩,⟨(R Z3094 u44 44),Z6729,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4116 u76 76),(R Z7292 u82 82),(R u86 Z283 86)⟩,⟨Z1362,(R (R Z5054 u76 76) u120 120),Z1362,Z1362⟩,⟨(R (R Z2479 u40 40) u44 44),Z6080,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z6821,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4424,Z7631,(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2654 20),Z6248,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3491,(R Z6916 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),Z4714,(R Z7753 u40 40),(R u15 Z732 15)⟩,⟨Z1942,(R Z5615 u100 100),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),Z6547,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3701,(R Z7103 u110 110),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3992 u72 72) u87 87),(R (R Z7231 u40 40) u82 82),(R u65 Z116 65)⟩,⟨Z1242,(R Z4920 u76 76),Z1242,Z1242⟩,⟨Z2300,Z5959,Z2300,Z2300⟩,⟨Z3119,Z6747,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z344 79),Z4166,(R Z7343 u94 94),(R u79 Z344 79)⟩,⟨Z1397,Z5110,Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6128 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6839,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4492,(R Z7672 u40 40),(R Z588 u44 44)⟩,⟨Z1770,(R Z5486 u87 87),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z6307 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R Z6994 u40 40),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4743 u72 72) u76 76),(R Z7781 u40 40),(R u15 Z759 15)⟩,⟨(R Z1975 u110 110),(R Z5756 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2956 113),Z6591,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3747,(R (R Z7124 u94 94) u110 110),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R Z7152 u40 40),(R u1 Z18 1)⟩,⟨Z917,(R (R Z4809 u72 72) u87 87),(R (R Z7819 u40 40) u110 110),Z917⟩,⟨(R (R Z2078 u72 72) u100 100),(R (R Z5786 u100 100) u120 120),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u106 Z3008 106),(R Z6652 u40 40),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4044 u72 72),(R Z7255 u82 82),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1295,(R (R Z4988 u76 76) u120 120),Z1295,Z1295⟩,⟨Z2356,Z6007,Z2356,Z2356⟩,⟨Z3191,Z6770,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z437 65),(R Z4336 u87 87),(R Z7446 u40 40),(R u65 Z437 65)⟩,⟨Z1471,Z5160,Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6175 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R Z6865 u40 40) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z4588 u100 100),(R Z7709 u94 94),Z676⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5548 u100 100) u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2774,Z6460,Z2774,Z2774⟩,⟨Z3613,(R Z7031 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7178 u82 82),Z35⟩,⟨(R u20 Z984 20),(R (R Z4839 u72 72) u100 100),Z7852,(R u20 Z984 20)⟩,⟨Z2135,(R Z5814 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6713,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4088 u76 76),(R (R Z7275 u40 40) u82 82),(R u65 Z239 65)⟩,⟨Z1318,(R (R Z5026 u76 76) u120 120),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6055,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6791,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R Z484 u42 42),Z4374,Z7588,(R Z484 u42 42)⟩,⟨(R Z1525 u22 22),Z5189,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2619,(R (R Z6217 u82 82) u110 110),Z2619,Z2619⟩,⟨Z3445,(R Z6894 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z702,(R Z4684 u120 120),(R Z7737 u110 110),Z702⟩,⟨Z1919,Z5577,Z1919,Z1919⟩,⟨(R u63 Z2824 63),(R (R Z6519 u94 94) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3661,(R Z7050 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R (R Z7216 u82 82) u94 94),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2211 u44 44),(R Z5867 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3099,Z6733,Z3099,Z3099⟩⟩,⟨⟨(R u86 Z293 86),Z4134,(R Z7300 u40 40),(R u86 Z293 86)⟩,⟨Z1369,(R Z5089 u87 87),Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z6095,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z6826,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R Z7641 u94 94),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5444 u87 87) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6264,Z2664,Z2664⟩,⟨Z3508,Z6931,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z741 15),(R Z4722 u120 120),(R Z7763 u110 110),(R u15 Z741 15)⟩,⟨Z1953,(R Z5640 u120 120),Z1953,Z1953⟩,⟨(R u49 Z2926 49),Z6559,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3716,Z7108,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u72 72),(R Z7236 u82 82),(R u65 Z127 65)⟩,⟨Z1259,(R (R (R Z4956 u76 76) u87 87) u100 100),Z1259,Z1259⟩,⟨Z2312,(R Z5964 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3128 63),(R Z6752 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4174,(R Z7351 u94 94),(R Z374 u24 24)⟩,⟨Z1404,Z5114,Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6845,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z618,Z4500,(R Z7683 u110 110),Z618⟩,⟨Z1787,(R (R Z5503 u87 87) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2717 49),Z6328,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3566,Z6999,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4748 u72 72) u76 76) u120 120),Z7794,(R u15 Z765 15)⟩,⟨Z1990,(R Z5760 u100 100),Z1990,Z1990⟩,⟨Z2972,(R Z6604 u40 40),Z2972,Z2972⟩,⟨Z3759,Z7129,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R Z7157 u40 40),(R u65 Z22 65)⟩,⟨Z963,(R Z4813 u72 72),(R (R Z7827 u40 40) u110 110),Z963⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z5791,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u63 Z3024 63),Z6667,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4052 u76 76),(R Z7259 u82 82),(R u1 Z201 1)⟩,⟨Z1299,(R (R Z4999 u76 76) u120 120),Z1299,Z1299⟩,⟨Z2363,Z6019,Z2363,Z2363⟩,⟨Z3196,Z6776,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),(R Z4348 u87 87),Z7458,(R u65 Z447 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5164,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2568 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R Z6870 u110 110),Z3395,Z3395⟩⟩,⟨⟨Z682,Z4616,(R (R Z7716 u40 40) u94 94),Z682⟩,⟨Z1879,Z5553,Z1879,Z1879⟩,⟨(R Z2778 u22 22),Z6483,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3637,Z7035,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R (R Z7184 u82 82) u110 110),(R u1 Z39 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z4864 u72 72) u100 100),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u106 Z2170 106),Z5827,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3071,(R Z6720 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4102 u76 76),(R Z7280 u82 82),Z262⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5035 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z6808,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4406,Z7594,(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5418 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6224 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R Z6906 u82 82) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4696,(R Z7744 u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6528 u94 94),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3668,(R Z7057 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3914 u87 87),(R Z7221 u82 82),(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4906 u76 76) u87 87),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u108 Z2224 108),(R Z5872 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3108,Z6738,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z308 15),Z4144,Z7322,(R u15 Z308 15)⟩,⟨Z1376,(R Z5098 u87 87),Z1376,Z1376⟩,⟨(R u49 Z2515 49),(R Z6104 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z6830 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4460 u120 120),(R Z7648 u110 110),(R u79 Z556 79)⟩,⟨Z1735,(R (R Z5467 u87 87) u100 100),Z1735,Z1735⟩,⟨Z2668,Z6272,Z2668,Z2668⟩,⟨Z3521,(R Z6982 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z746 79),Z4732,Z7767,(R u79 Z746 79)⟩,⟨Z1960,Z5652,Z1960,Z1960⟩,⟨(R u49 Z2932 49),Z6568,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3724,Z7115,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z139,(R Z4014 u72 72),(R (R Z7240 u82 82) u94 94),Z139⟩,⟨Z1282,(R (R (R Z4963 u76 76) u87 87) u120 120),Z1282,Z1282⟩,⟨Z2319,Z5979,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6756 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4182,Z7360,(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1414 20),Z5126,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2536 113),(R Z6144 u40 40),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z6849 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z643,Z4512,(R Z7688 u94 94),Z643⟩,⟨Z1808,(R (R Z5507 u87 87) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6348,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3577,(R Z7009 u40 40),Z3577,Z3577⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4754 u72 72),(R Z7800 u40 40),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2006,(R (R Z5765 u100 100) u120 120),Z2006,Z2006⟩,⟨Z2987,Z6619,Z2987,Z2987⟩,⟨Z3763,Z7135,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R Z7167 u110 110),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4820 u72 72),(R Z7831 u40 40),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),(R Z5804 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6692 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4068 u76 76),(R (R Z7265 u40 40) u82 82),(R u65 Z221 65)⟩,⟨Z1303,(R (R Z5016 u76 76) u100 100),Z1303,Z1303⟩,⟨(R Z2370 u42 42),Z6027,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3200,Z6781,Z3200,Z3200⟩⟩,⟨⟨Z459,(R Z4356 u87 87),(R Z7571 u40 40),Z459⟩,⟨(R Z1499 u95 95),Z5178,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2573 113),(R Z6199 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3415,(R Z6879 u110 110),Z3415,Z3415⟩⟩,⟨⟨Z687,(R Z4640 u120 120),(R Z7722 u94 94),Z687⟩,⟨Z1893,Z5557,Z1893,Z1893⟩,⟨(R u86 Z2797 86),Z6492,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3644,(R Z7041 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7189 u82 82),(R u1 Z43 1)⟩,⟨Z1023,(R Z4870 u72 72),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5854 u120 120),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3084,(R Z6724 u40 40),Z3084,Z3084⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4110 u76 76) u120 120),(R (R Z7288 u82 82) u110 110),(R Z272 u22 22)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5048 u76 76) u120 120),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6071,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),Z6817,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4415,(R Z7616 u40 40),(R u15 Z513 15)⟩,⟨Z1659,(R Z5429 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6232 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R Z6911 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R Z7748 u40 40),(R u15 Z727 15)⟩,⟨Z1932,(R Z5608 u100 100),Z1932,Z1932⟩,⟨(R Z2881 u24 24),Z6539,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3686,(R Z7096 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3976 u72 72) u76 76),(R (R Z7227 u82 82) u94 94),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R Z4916 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2274 108),Z5942,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3113 108),Z6742,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4152 u100 100),Z7333,(R u15 Z317 15)⟩,⟨(R Z1392 u95 95),Z5102,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2524 49),Z6119,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z6835 u94 94) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z576,Z4468,(R Z7667 u40 40),Z576⟩,⟨(R u106 Z1756 106),(R (R Z5472 u87 87) u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6284,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3539,(R Z6990 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4738 u72 72) u76 76),Z7774,(R u79 Z751 79)⟩,⟨Z1969,(R Z5671 u100 100),Z1969,Z1969⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3741,(R Z7119 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4028 u72 72),(R (R Z7245 u82 82) u94 94),(R u20 Z158 20)⟩,⟨Z1287,(R (R Z4969 u76 76) u100 100),Z1287,Z1287⟩,⟨(R Z2342 u110 110),Z5991,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),(R Z6761 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4316 u87 87),(R Z7394 u110 110),(R u1 Z411 1)⟩,⟨(R u96 Z1433 96),(R Z5151 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2540 113),(R Z6156 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z6854,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4572 u100 100),(R (R Z7693 u94 94) u110 110),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R Z5518 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6416,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7014,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4764 u72 72),Z7805,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R (R Z5776 u100 100) u120 120),Z2015,Z2015⟩,⟨(R Z2991 u42 42),(R Z6631 u40 40),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3773,Z7142,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29909 ok29909)
