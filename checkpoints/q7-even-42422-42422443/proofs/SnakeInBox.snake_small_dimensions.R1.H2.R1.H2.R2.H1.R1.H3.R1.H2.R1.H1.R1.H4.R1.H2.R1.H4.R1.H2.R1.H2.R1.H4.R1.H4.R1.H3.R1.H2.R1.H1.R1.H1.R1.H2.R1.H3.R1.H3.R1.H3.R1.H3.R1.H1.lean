import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s36576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 7748515297854340235284) (lf 57349)) (node (lf 1826959) (lf 1116999922857476160) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 837761897184313384) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 122607492284452) (lf 1990887) (lf 1990887))) (node (node (lf 9731907717) (lf 3195205) (lf 1098993765584617508) (lf 9731907717)) (node (lf 7181033515) (lf 1116971880478572560) (lf 7181033515) (lf 7181033515)) (node (lf 1053955576127045770) (lf 100063074762804) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194637) (lf 1004410481391730744) (lf 7584194637) (lf 7584194637))) (node (node (lf 936828446616682632) (lf 3383707) (lf 115461338054716) (lf 936828446616682632)) (node (lf 29140480991253) (lf 116553870114840) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056162730178) (lf 954865383100809274) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 8707628889501600137224) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 878301994170105896) (lf 8117477220718175928376) (lf 10537361547)) (node (lf 136352328261814) (lf 837755296490618908) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120868889) (lf 14965792804) (lf 8120868889) (lf 8120868889)) (node (lf 139104664395965) (lf 7748434228663000907788) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204363) (lf 3473695) (lf 882798990016725028) (lf 1204363)) (node (lf 303139) (lf 963886881576763476) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1134999473396219944) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 1004413778718703654) (lf 1941733) (lf 1941733))) (node (node (lf 13624500363) (lf 3162451) (lf 8707691956389057855526) (lf 13624500363)) (node (lf 4093992973) (lf 7896134284241535614992) (lf 4093992973) (lf 4093992973)) (node (lf 59929625501773) (lf 105560632983604) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040714415) (lf 1004417079266902084) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 954870333050617872) (lf 134153975529546) (lf 14161207443)) (node (lf 1499191) (lf 102262098051096) (lf 1499191) (lf 1499191)) (node (lf 6241820741) (lf 9150539929242110165056) (lf 6241820741) (lf 6241820741)) (node (lf 8658034805) (lf 7674692286165279014920) (lf 8658034805) (lf 8658034805))) (node (node (lf 85837127537679366701088780) (lf 954858784151683107) (lf 7674755365147364638780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 864776895462899740) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 8117450174931155845132) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 846774590507466788) (lf 4630814725)) (node (lf 56628540203047) (lf 756683904919994384) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 9298140890235679752232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 14966784056) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771571798148) (lf 3490145) (lf 8117414162626811232298) (lf 85771571798148)) (node (lf 11142328850567594819598) (lf 85767007469592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858267791) (lf 116555749425204) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 1062972121565462608) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 107214597963800) (lf 8707691962986127622194) (lf 117108525670533)) (node (lf 135801968418983) (lf 138546787221528) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 963886874261880908) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599019) (lf 882782497342259212) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 13087146036) (lf 8707773037675025088580) (lf 121508719763613)) (node (lf 4094124085) (lf 7896161312436369653788) (lf 4094124085) (lf 4094124085)) (node (lf 68725718556701) (lf 1004417075508805644) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056893) (lf 846758097832935444) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 1098981670956531748) (lf 13355835527)) (node (lf 31338833174565) (lf 756683905725431824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712325) (lf 7822284274044454305838) (lf 1712325) (lf 1712325)) (node (lf 7181262891) (lf 15839518828) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 120958225186866) (lf 7600842263877932630150)) (node (lf 92487031319406406267060242) (lf 1134999473395925016) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843418129) (lf 864791191529979958) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676543674628493180980) (lf 6567707497755597504520) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 963870385950048390) (lf 136352529055768) (lf 8707800049377184710706) (lf 963870385950048390)) (node (lf 35737953542185) (lf 136347495825432) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 9150539936938691559502) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8117333081340843999244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 927843788759089210) (lf 9003002015344788996178) (lf 188431)) (node (lf 106115557187741) (lf 927833887449972776) (lf 106115557187741) (lf 106115557187741)) (node (lf 761937) (lf 1004410478975811604) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 114359142055956) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 9002902902068126203924) (lf 155655)) (node (lf 4362346525) (lf 119859854393420) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601592) (lf 7822284270745919422504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 122608700391460) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3162439) (lf 93469628776486) (lf 1006739467)) (node (lf 102816082649227) (lf 7822239221555506102288) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140427) (lf 102259682132020) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906717924) (lf 945860937456959544) (lf 15906717924) (lf 15906717924))) (node (node (lf 1204243) (lf 89619861536784) (lf 111063828348996) (lf 1204243)) (node (lf 33538930286613) (lf 136347495333912) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 981890277923455040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 107761266884616) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 927848736896958504) (lf 9002956965054864048184) (lf 14698111123)) (node (lf 1531963) (lf 963856087936040988) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 7748461250260765179916) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3195173) (lf 11945787428) (lf 1597587)) (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9150512894450206359592) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 12819185706) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946296333) (lf 3211609) (lf 108863060230186) (lf 1946296333)) (node (lf 7315365925) (lf 954842293356625936) (lf 7315365925) (lf 7315365925)) (node (lf 51132458639373) (lf 116553870311476) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171728) (lf 1099000917779185732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7748434236364146507923) (lf 107212048302096) (lf 134154378182736) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 954868679756480536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704818709) (lf 9298122889031309770816) (lf 5704818709) (lf 5704818709)) (node (lf 136905775554745) (lf 8707745983091911983112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736230924) (lf 100066497314868) (lf 8117504244514963456060) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 9150449837458353291292) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 936846584397053988) (lf 13221601413)) (node (lf 96218610196615) (lf 79169937670160) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664488512300269574) (lf 837765192095268910) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16711999657) (lf 14966882372) (lf 16711999657) (lf 16711999657))) (node (node (lf 5301723147) (lf 3260771) (lf 8707773023381373927466) (lf 5301723147)) (node (lf 131403384938639) (lf 85769423388696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 117655261069364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558232961156) (lf 107215269134360) (lf 8117414167024857743410) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1117005965339246616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 1135023662652096588) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315707) (lf 945832893064970252) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730829) (lf 864791194952532022) (lf 8707809066472044118084) (lf 121508719730829)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 121510733455517) (lf 1099000914021089292) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034753) (lf 1098959680723779604) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 1062957271447273508) (lf 7305658333200028598407)) (node (lf 10920724715757726105608) (lf 7895963147455695224848) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663051) (lf 7822347324439237607470) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1004406082942500914) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3424633) (lf 107764488110136) (lf 44531361882121)) (node (lf 837769598262853778) (lf 95662612267032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 1116992771199696950) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 765686706262540296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410069) (lf 878301993364799516) (lf 9003001997752602951730) (lf 3825410069)) (node (lf 66524279119913) (lf 756690502795198492) (lf 66524279119913) (lf 66524279119913)) (node (lf 999917328870719638) (lf 963886876006727764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245757) (lf 107761535320076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 1116999922454822970) (lf 1319063) (lf 1319063)) (node (lf 105565801365660) (lf 1116985074618105896) (lf 105565801365660) (lf 105565801365660)) (node (lf 942181) (lf 1004417076045676564) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 134150351650836) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 9002956945263654748180) (lf 1138821)) (node (lf 270361) (lf 138549404860492) (lf 270361) (lf 270361)) (node (lf 106115557171361) (lf 9150449844055423057960) (lf 106115557171361) (lf 106115557171361)) (node (lf 1597603) (lf 122609640030244) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3342663) (lf 107763280150566) (lf 9597722763)) (node (lf 837765199679471754) (lf 927820693310636048) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710789) (lf 102262098051124) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 1099000916973879352) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 107212047810576) (lf 129755526299716) (lf 5570256915)) (node (lf 64325255864341) (lf 927841584031383576) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433491) (lf 7822347334334842257472) (lf 7852433491) (lf 7852433491)) (node (lf 16712130743) (lf 134149546344456) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 92369916395560) (lf 7453367414664683094076) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 819740899189112860) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696388745191374874) (lf 1004393985495842824) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056891) (lf 7305757406889440149516) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 13288128548) (lf 1409359877)) (node (lf 6778331173) (lf 1117010368419266646) (lf 6778331173) (lf 6778331173)) (node (lf 1613893) (lf 954855487496159272) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1004410480452206634) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 134151828045866) (lf 81000833945388945089052676)) (node (lf 1351139265865924644) (lf 9298140877041540218896) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 44535523139655) (lf 136347495530548) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 1062972120894373958) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 107212852920344) (lf 129757136912476) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 1116998268757737496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327672045589) (lf 1116998268758130752) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114361) (lf 6567707499954620760076) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186381) (lf 113262784528436) (lf 8707854098070271393852) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 963856087936237596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 12818939916) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 8707773006888699510796) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 846777889042399268) (lf 2617319431)) (node (lf 127005875364007) (lf 79172353589264) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 1116988373152989230) (lf 15503909063) (lf 15503909063)) (node (lf 1876137) (lf 14966931530) (lf 1876137) (lf 1876137))) (node (node (lf 9731956871) (lf 3375473) (lf 8707854088174666743850) (lf 9731956871)) (node (lf 1071961176664227982) (lf 837761893560287256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 1135026961187029044) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 630578717038575624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 116553870237720) (lf 7748515314347014651954) (lf 3691192343)) (node (lf 31339772813337) (lf 116555749425176) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 1135024762163740748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298289549712696230074) (lf 6789149493632830849036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 954870335600754742) (lf 9003074065242245660740) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 1116978477548830748) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510666338460) (lf 1004396185324437524) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249050873) (lf 6789167512429386874900) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 1098987168514752548) (lf 9740061023700435124228)) (node (lf 1333096278779002888) (lf 7822203192758487072784) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 99740291179273090748661770) (lf 9150539919346505515054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1004413779524010034) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3375485) (lf 115461069619256) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 95665028186136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 1116992771199991862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 882780298319003656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84626873552489231146975240) (lf 927831143905607708) (lf 8707709980683172020280) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 7822176177757792567324) (lf 66524816023577) (lf 66524816023577)) (node (lf 712789) (lf 1117009263874408532) (lf 712789) (lf 712789)) (node (lf 141304224719085) (lf 115458116829196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269911) (lf 954868685058244672) (lf 1269911) (lf 1269911)) (node (lf 138551150198940) (lf 7600878305864728363048) (lf 138551150198940) (lf 138551150198940)) (node (lf 876579) (lf 1062954525352886292) (lf 876579) (lf 876579)) (node (lf 3260681) (lf 7305712375291212873748) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 846767993437601828) (lf 1138823)) (node (lf 10805813393) (lf 113260637323342) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933595545760) (lf 963862685006004264) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693605) (lf 12819152934) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3408207) (lf 129753513033766) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 79172354015248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 927847081589604404) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 1004418178241675324) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 878307490117713936) (lf 129755660517446) (lf 10403094675)) (node (lf 64324987297813) (lf 1116992771199516696) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995624981) (lf 9298086860234290741312) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 1135014319756378152) (lf 8707746011679214305340) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 7600896313666168111132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139083) (lf 860288693024784392) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007679) (lf 7305793435686459179020) (lf 1007679) (lf 1007679)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 14764703780) (lf 2483134469)) (node (lf 30239724216359) (lf 136352529055856) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 963862686750916648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892551) (lf 1062972119015325738) (lf 1892551) (lf 1892551))) (node (node (lf 702640716170477700) (lf 3375457) (lf 7453313361573549899818) (lf 702640716170477700)) (node (lf 1433647) (lf 756690501989793816) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758518798) (lf 113257214492724) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7718199347) (lf 1062960575552520266) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840614172431630340) (lf 10939170840) (lf 7231952437086679138354) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 117653516156952) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785941) (lf 963883575726948428) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 9395535884) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 117653516083252) (lf 8707755023276515573828) (lf 103914654638229)) (node (lf 35738222026805) (lf 1134992876326453276) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241820701) (lf 1004403881369075724) (lf 6241820701) (lf 6241820701)) (node (lf 1958079) (lf 8707854071681992327180) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 1098979471933243428) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 702640710196887568) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027382981) (lf 9150404811357684154414) (lf 14027382981) (lf 14027382981)) (node (lf 7315742795) (lf 14966997074) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3482023) (lf 108863597101106) (lf 13892706443)) (node (lf 63225878470707) (lf 954855485616750616) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465169) (lf 7822257256844736544822) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 7231754255613330292744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 119859854393368) (lf 9002902918560800620594) (lf 14429642899)) (node (lf 66524816023607) (lf 1117010363385823256) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986667603) (lf 138546787516492) (lf 7986667603) (lf 7986667603)) (node (lf 68727329235005) (lf 7305676342096147333132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 1116992774085738550) (lf 8707809069770579001418) (lf 270359)) (node (lf 4094074909) (lf 819747494782468136) (lf 4094074909) (lf 4094074909)) (node (lf 138553297895580) (lf 1004400583371014164) (lf 138553297895580) (lf 138553297895580)) (node (lf 3162371) (lf 101165002326036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 990906273405468708) (lf 92918464454791)) (node (lf 12416524425) (lf 927820693310439440) (lf 12416524425) (lf 12416524425)) (node (lf 129206509461643) (lf 864791188308672564) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194667) (lf 1062972119552196658) (lf 7584194667) (lf 7584194667))) (node (node (lf 114908697043081) (lf 3473789) (lf 107764756545596) (lf 114908697043081)) (node (lf 64325255864371) (lf 102258474123288) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361361107) (lf 9298023806540972556346) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004498644) (lf 91268592222216) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959644179) (lf 1116999920441557020) (lf 7748515317645549535288) (lf 3959644179)) (node (lf 136902151184567) (lf 9150341751067296202780) (lf 136902151184567) (lf 136902151184567)) (node (lf 712729) (lf 9298276023513268551766) (lf 712729) (lf 712729)) (node (lf 141304224653501) (lf 6789203536828359393292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237135) (lf 981891934036115520) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 9150404808059149271080) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 122606686879780) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8707691946493453205524) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 8117450179329202356244) (lf 155653)) (node (lf 8191210140627507527822) (lf 1135014321366990912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 9150422822457658785832) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 105015708942372) (lf 1892547) (lf 1892547))) (node (node (lf 11342585993) (lf 3260741) (lf 1062970465587003428) (lf 11342585993)) (node (lf 3959775243) (lf 1134986279256490000) (lf 3959775243) (lf 3959775243)) (node (lf 1053962173196812426) (lf 1116992771199516724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501005) (lf 1004411580903374904) (lf 8389501005) (lf 8389501005))) (node (node (lf 936836693155233932) (lf 3408255) (lf 120958896275516) (lf 936836693155233932)) (node (lf 64324987412517) (lf 117653515960344) (lf 64324987412517) (lf 64324987412517)) (node (lf 8043744303020015894674) (lf 9150548933142830039098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 97865662087176) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 837761900606865448) (lf 8707773031077955321912) (lf 12550643867)) (node (lf 136351858475176) (lf 864776894657495068) (lf 136351858475176) (lf 136351858475176)) (node (lf 991257) (lf 122606687084582) (lf 991257) (lf 991257)) (node (lf 139104127525053) (lf 6936804511016068513804) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335435) (lf 3490079) (lf 936842186350477348) (lf 1335435)) (node (lf 319523) (lf 981901280086278228) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7822347321140702724136) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 1004417077253636134) (lf 2007269) (lf 2007269))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 101166478721066) (lf 7453250302387237781643)) (node (lf 7315365931) (lf 927820695592353808) (lf 7315365931) (lf 7315365931)) (node (lf 51132727140365) (lf 1116998268757737524) (lf 51132727140365) (lf 51132727140365)) (node (lf 1076488969238724782) (lf 1004418178778546244) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 963877532305375248) (lf 115462680232016) (lf 12013756563)) (node (lf 31339772796967) (lf 1135009369000722456) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852499029) (lf 9298113881832055013440) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 8707709954294892953608) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 7748542341442337062972) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 7600923335263932383260) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 1098983321566609416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 8707745985290935238668) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 882803388063301668) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 79168327057424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1116985074618597416) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 12819333180) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3514795) (lf 8707746001783609655338) (lf 1171471)) (node (lf 96218744414351) (lf 927827290380009496) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 1117009263874179124) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880275) (lf 1099000918584492112) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 102265520603160) (lf 9002839868166017318962) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 954876376337989656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 981901273039798348) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 891789696731217932) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 136350381572148) (lf 8117504248913009967172) (lf 103914386137229)) (node (lf 33539064504349) (lf 8043735265026314502172) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718491165) (lf 1004418175020449804) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 882786895388770324) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 909834881834975268) (lf 11208417415)) (node (lf 22542605918217) (lf 756683907336044560) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613961) (lf 9150449847353957941294) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 16376127604) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3309941) (lf 129754318340146) (lf 1187857)) (node (lf 102816619585683) (lf 95661001654296) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965201) (lf 9150449851752004452406) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187076642734132) (lf 6789068426640514777096) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1677910025) (lf 138551552344088) (lf 9002947954557074407474) (lf 1677910025)) (node (lf 35737953542169) (lf 138546787516440) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 9298113889528636407886) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 97865930522636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 516111) (lf 963877535123947578) (lf 9003074072938827055186) (lf 516111)) (node (lf 139101174472891) (lf 954855485616848936) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337443753263136) (lf 891817739512496148) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3293443) (lf 115458653700116) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8117477200926966628372) (lf 155659)) (node (lf 270365) (lf 10939662412) (lf 270365) (lf 270365)) (node (lf 96718788228421268288241696) (lf 7896071247040891846696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 122608834625572) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3211591) (lf 97867675353126) (lf 2885787659)) (node (lf 129205167055019) (lf 9150404794865009737744) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162635) (lf 927843783054671924) (lf 59928820162635) (lf 59928820162635)) (node (lf 16913375466) (lf 1004418177973239864) (lf 16913375466) (lf 16913375466))) (node (node (lf 3422724115) (lf 107212047581200) (lf 114362363281476) (lf 3422724115)) (node (lf 64325524332597) (lf 138546787024920) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 105560633081920) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 114358336749576) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 954855490918711336) (lf 8707854095871248138296) (lf 12550627467)) (node (lf 33539064487979) (lf 85769423585308) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978123) (lf 1004384089891045384) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513899808129212) (lf 8117396131735627300876) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 12348489764) (lf 7158066364012550996100)) (node (lf 1400995) (lf 117658683834454) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 9298086847040151207976) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 14966669354) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3277145) (lf 114360618450986) (lf 42333143965709)) (node (lf 7315169293) (lf 9298113855443775946768) (lf 7315169293) (lf 7315169293)) (node (lf 59928551661581) (lf 117653516156980) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242064) (lf 1004413780866187334) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1220629) (lf 1116982327450206224) (lf 120960372670546) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 963875879145439256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 981890279399964736) (lf 7852433429) (lf 7852433429)) (node (lf 16712130745) (lf 9002947931467330224136) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 107214597963828) (lf 8707800054874742849596) (lf 86322065875085)) (node (lf 138001260109979) (lf 9298023790048298139676) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869909) (lf 122604942032908) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 7674755338759085572108) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 945853783786012708) (lf 13221666949)) (node (lf 127005338443943) (lf 927820693310210064) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736546106338197510) (lf 864786790262145070) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892521) (lf 13289119814) (lf 1892521) (lf 1892521))) (node (node (lf 5301723143) (lf 3309923) (lf 8707800044979138199594) (lf 5301723143)) (node (lf 855780147877691534) (lf 1116978477548142616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 1117010363385823284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 10939367448) (lf 9002857882564526833714) (lf 954848892909928580)) (node (lf 1515577) (lf 1135020364117164056) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 981902372551442508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 990868890009763852) (lf 16846250203) (lf 16846250203))) (node (node (lf 6936696433977169445004) (lf 878307492667850806) (lf 9002956971651933814852) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 122605478903828) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056881) (lf 91269397528596) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3473723) (lf 1098986069003108388) (lf 1122313)) (node (lf 1333096278779019300) (lf 756683909751963664) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 50033081294923) (lf 9150512897748741242926) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 882810542271004722) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 3449251) (lf 108863999754296) (lf 10035389081661512728588)) (node (lf 1089973376620322978) (lf 927837185984806936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222141603906) (lf 7896161326730020814902) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 9127100424) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2214797321) (lf 878307490923020316) (lf 7231970454783723536440) (lf 2214797321)) (node (lf 66524279119897) (lf 7084306414808068325404) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553951382) (lf 9150548947436481200212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 108861046964236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 105564055633984) (lf 1319055) (lf 1319055)) (node (lf 138551351550138) (lf 1134999473396023336) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 945860935041040404) (lf 876647) (lf 876647)) (node (lf 3383707) (lf 6789203541226405904404) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8707854076080038838292) (lf 1204357)) (node (lf 4362346513) (lf 138551552344140) (lf 4362346513) (lf 4362346513)) (node (lf 141300197728441) (lf 9298023796645367906344) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 129757338239012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3162443) (lf 108862791794726) (lf 10403029131)) (node (lf 1053944579064422562) (lf 954842291477512208) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 1116994970222805044) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 891816085010505788) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 837759150552727568) (lf 134153572876356) (lf 5570453523)) (node (lf 33538661720085) (lf 954863182198259736) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933397) (lf 7896134310629814681664) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 6789203534629336137736) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 107213658914856) (lf 7674728343549600366652) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 9150404801462079504412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12765696388745191309338) (lf 12818907144) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056879) (lf 7453331359479384997900) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 13556596772) (lf 2483101701)) (node (lf 6778429477) (lf 1135024766928781398) (lf 6778429477) (lf 6778429477)) (node (lf 11953940565911115702338) (lf 9150539916047970631720) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 1004411579963850794) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3490139) (lf 6936804527508742930474) (lf 86321394720907)) (node (lf 1351139265865924620) (lf 1116971880479064080) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 43435743043599) (lf 138546787221556) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801187861) (lf 92369915805720) (lf 134155183489116) (lf 46732801187861)) (node (lf 101717107957927) (lf 1135012667535654936) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1135012667536048192) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018041) (lf 7305577262904345001996) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230797) (lf 116559171977268) (lf 9003002003250161090620) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 981870486714155036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 14966423564) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 8707800028486463782924) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 891813885987192868) (lf 4764803079)) (node (lf 127005875298439) (lf 1116971880478343184) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430036103) (lf 1135002771930906670) (lf 14430036103) (lf 14430036103)) (node (lf 2039977) (lf 13960208464) (lf 2039977) (lf 2039977))) (node (node (lf 11745239183) (lf 3408241) (lf 101167015591986) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 864783491727163416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 136347495825460) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 6272523563778688778248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691175955) (lf 116561319460888) (lf 8707746006181656166450) (lf 3691175955)) (node (lf 66524279136309) (lf 1117009263874179096) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653250196) (lf 1117012562409111628) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072701) (lf 93467883945996) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 963870386754863158) (lf 8707773038774536716358) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 1134992876326748188) (lf 4362575901) (lf 4362575901)) (node (lf 1135028616763703452) (lf 12819005460) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050817) (lf 7305676346494193844244) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 945866977925742628) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 819734300642934800) (lf 101716168335497) (lf 101716168335497)) (node (lf 99740291233316286277107722) (lf 9298113871936450363438) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 1004417078058942514) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 3391869) (lf 120958627840056) (lf 114908697059469)) (node (lf 33538930286643) (lf 1116988373152940056) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953392339) (lf 7600923351756606799930) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 936823494652755976) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 927848736091652124) (lf 9002857885863061717048) (lf 1269787)) (node (lf 66524279021593) (lf 7895963154052764991516) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120885333) (lf 1135023662652325972) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719069) (lf 120955675049996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269903) (lf 954870336271843392) (lf 1269903) (lf 1269903)) (node (lf 138551351550108) (lf 7822239234749645635624) (lf 138551351550108) (lf 138551351550108)) (node (lf 106994141370981130044981282) (lf 1062972117538930708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 7748434233061047418900) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1062940778772611108) (lf 1204359)) (node (lf 12953329821) (lf 113262784806990) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 981877083783921704) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3457359) (lf 134151559610406) (lf 13624270987)) (node (lf 4093992997) (lf 1116971880478769168) (lf 4093992997) (lf 4093992997)) (node (lf 51132727140421) (lf 954868679756480564) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 1099000917242314812) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 107212048007184) (lf 114362765934666) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 1135007169977434136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158341) (lf 7896161332227578953792) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 7674674271766769500168) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 95668450787374) (lf 7453376421863937851452) (lf 51129237020685)) (node (lf 103916399648939) (lf 7822257242551085383708) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 1004403881100640264) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 7453367388276404027404) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3522857) (lf 15838576676) (lf 4630618117)) (node (lf 30239321546759) (lf 138551552344176) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 9150548923247225389096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892519) (lf 12819251250) (lf 1892519) (lf 1892519))) (node (node (lf 79174300680324) (lf 3408225) (lf 7748461266753439596586) (lf 79174300680324)) (node (lf 11142112669538808283150) (lf 85765396856856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912858300615) (lf 1117005965339246644) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 1062972121162809418) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371454885892) (lf 4496719896) (lf 7305739413381651562546) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 119852807847960) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 981897974504865868) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615675) (lf 801717702841630732) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 117660831105076) (lf 7674755369545411149892) (lf 121506840682645)) (node (lf 4362575931) (lf 7822347314543632957468) (lf 4362575931) (lf 4362575931)) (node (lf 8389369933) (lf 860290892316508172) (lf 8389369933) (lf 8389369933)) (node (lf 9445859000902036996286) (lf 9932406804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 909830483788398628) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 702640711807500304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630405) (lf 7822257252446690033710) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 14765514844) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 3506545) (lf 111062620389426) (lf 11745222791)) (node (lf 92487031319406406334308386) (lf 963862685005709336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843434513) (lf 9150422830154240180278) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 8707493781512778776584) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 10939662360) (lf 7748542335944778924082) (lf 12282159239)) (node (lf 31339772715033) (lf 1135024762163740696) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839151127) (lf 1135043453861691468) (lf 5839151127) (lf 5839151127)) (node (lf 68726792364093) (lf 7453250294686092181516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 1116999922186387510) (lf 8707854105766852788298) (lf 270351)) (node (lf 8389107765) (lf 837761893560385576) (lf 8389107765) (lf 8389107765)) (node (lf 1827035) (lf 860288693830090772) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 103364025614356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907719) (lf 3522881) (lf 1062963868517138468) (lf 9731907719)) (node (lf 101166412513416) (lf 954842291477315600) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314768011) (lf 100060658843700) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584194661) (lf 1099000916571226162) (lf 7584194661) (lf 7584194661))) (node (node (lf 114909770817677) (lf 3506557) (lf 108864268189756) (lf 114909770817677)) (node (lf 33538661834789) (lf 105557411659800) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410819158163) (lf 954865381221695546) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513980628) (lf 8707610875103090622472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107127827) (lf 92369915904040) (lf 8117450199120411656248) (lf 6107127827)) (node (lf 136901614297257) (lf 9297915703657241051164) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120885273) (lf 1135026961187209306) (lf 8120885273) (lf 8120885273)) (node (lf 141304224522429) (lf 7231925394598193938444) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564823) (lf 105564055928896) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 9297978760649094119464) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 122606955348004) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 7305757411287486660628) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286725) (lf 3391763) (lf 8707745989688981749780) (lf 286725)) (node (lf 2214830105) (lf 116561319460940) (lf 2214830105) (lf 2214830105)) (node (lf 1581121) (lf 864783492532666408) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 122607894986788) (lf 1892515) (lf 1892515))) (node (node (lf 756683911430455428) (lf 3293509) (lf 1098999263142838308) (lf 756683911430455428)) (node (lf 7181131819) (lf 7084369458605781860368) (lf 7181131819) (lf 7181131819)) (node (lf 8634058124478159274122) (lf 1135007169977434164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 1004413779926663224) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155233928) (lf 3441023) (lf 129754989428796) (lf 936836693155233928)) (node (lf 64324987412501) (lf 119852807651352) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 927847081589702720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 101164197019656) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698127515) (lf 878304193193394216) (lf 8707800052675719594040) (lf 14698127515)) (node (lf 1116998273120780456) (lf 85767007666204) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1549304248285167640) (lf 122607492390962) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9445872513900345131228) (lf 7231952416195958210572) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597579) (lf 3522847) (lf 945849385739436068) (lf 1597579)) (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 614467) (lf 7896134297435675148328) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 1004418176765280294) (lf 1876165) (lf 1876165))) (node (node (lf 1155085) (lf 3293523) (lf 103365502009386) (lf 1155085)) (node (lf 7315218445) (lf 9150512881256066826256) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162573) (lf 1135012667535654964) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577380161132323242064) (lf 1062972120760156228) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 120960238452816) (lf 14161240211)) (node (lf 30239992635415) (lf 105558217064472) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820693) (lf 963875880890449984) (lf 6241820693) (lf 6241820693)) (node (lf 13872528070710259515448) (lf 9002857859474782650376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280076) (lf 95668451278894) (lf 8117477222917199183932) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 7822284264148849655836) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 1099000913752653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 7453376395475658784780) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 891810587452260388) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 819734300642705424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 1134999473396514856) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 14966816828) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3539297) (lf 8707755008982864412714) (lf 3154255887)) (node (lf 131403384971431) (lf 954848888546885656) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 1135023662652096564) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1062972121699680338) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 107214866432024) (lf 7453331380370105925682) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 963883575726948376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 116555749425228) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 909804095509135372) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 136352529055796) (lf 8707800059272789360708) (lf 121506572181645)) (node (lf 68723570860085) (lf 954848890426392604) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121517887267174711324) (lf 1062954524816015372) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658034801) (lf 891794094777729044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 945863679390810148) (lf 13355901063)) (node (lf 31338833174537) (lf 7600815242275805528080) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712265) (lf 9298023799943902789678) (lf 1712265) (lf 1712265)) (node (lf 16846266603) (lf 16376389748) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 3342709) (lf 134152364916786) (lf 9346855575561)) (node (lf 133603213631667) (lf 819750793317302296) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448465) (lf 9298023804341949300790) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 8707529810309797806088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31337759285257) (lf 878294296783290396) (lf 9002956961756329164850) (lf 31337759285257)) (node (lf 66524816023605) (lf 1135043453861691416) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 9150548944137946316878) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245805) (lf 101164465455116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551816850932691550222) (lf 102265521045562) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 139100906021021) (lf 963862685005807656) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 120956211920916) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8707773011286746021908) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 13087146060) (lf 2214797329) (lf 2214797329)) (node (lf 11806492703664705601568) (lf 8043645199630836695080) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 122609103093796) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3260743) (lf 101166210285606) (lf 5033271307)) (node (lf 129204361715851) (lf 9150449830861283524624) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535388921869) (lf 954865381221548084) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554371817700) (lf 1062972119954849848) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 115461874925636) (lf 5570207763)) (node (lf 31339638464533) (lf 864791188308672536) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820755) (lf 1116998268757835840) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 120955406614536) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 963862690173468712) (lf 9003074058645175894072) (lf 14698111115)) (node (lf 67624059232299) (lf 1116978477548339228) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398212635) (lf 105012487553032) (lf 51133398212635) (lf 51133398212635)) (node (lf 9335178535360133824700) (lf 8707691942095406694412) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3309861) (lf 12616957988) (lf 1089541)) (node (lf 1466531) (lf 117660831318102) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7896161319033439420456) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1004400584847409194) (lf 1892455) (lf 1892455))) (node (node (lf 5167521805) (lf 3359067) (lf 120957688315946) (lf 5167521805)) (node (lf 7315365901) (lf 9150548910053085855760) (lf 7315365901) (lf 7315365901)) (node (lf 59929625468941) (lf 119852807847988) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723024) (lf 1004417079401119814) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 29139004497941) (lf 1116999919636250640) (lf 129756465823826) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 981890277923356696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 9150566950839874437184) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018101) (lf 666609713080860684) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186389) (lf 10939367476) (lf 9002947960054632546364) (lf 103914386186389)) (node (lf 7010609527555859234970) (lf 927827290380402716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869901) (lf 860280996711710732) (lf 6241869901) (lf 6241869901)) (node (lf 2056415) (lf 7748542315054057996300) (lf 2056415) (lf 2056415)))) (node (node (node (lf 882786900221427845) (lf 3457327) (lf 990889780730806308) (lf 882786900221427845)) (node (lf 100616656707719) (lf 954842291477086224) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 95662612316206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040037) (lf 14966898758) (lf 2040037) (lf 2040037))) (node (node (lf 5301985295) (lf 3342691) (lf 8707809052178392956970) (lf 5301985295)) (node (lf 1071961176664260774) (lf 92362466721816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 1135024762163740724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558702747780) (lf 13086851096) (lf 7305793456577180106802) (lf 116558702747780)) (node (lf 35737953558581) (lf 963886874261880856) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 117655261069388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250171) (lf 91268860657676) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117288054694580748428) (lf 927841589735833654) (lf 8707854102468317904964) (lf 8117288054694580748428)) (node (lf 4362575925) (lf 9150566931048665137180) (lf 4362575925) (lf 4362575925)) (node (lf 139103053717661) (lf 1004393986301149204) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969217) (lf 6936723450620822208532) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 909835981346619428) (lf 22541666230281)) (node (lf 1333088032240467976) (lf 9150341744470226436112) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 50033081278475) (lf 7896161322331974303790) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1004410480989077554) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661512728584) (lf 3187075) (lf 111063023042616) (lf 10035389081661512728584)) (node (lf 1089971177395601554) (lf 954858784151683096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102157552558725185994768402) (lf 954863184077553718) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 801715503818375176) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825475609) (lf 89620667269148) (lf 7453331383668640809016) (lf 3825475609)) (node (lf 35737953443865) (lf 756690504405811228) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553853078) (lf 9298122900026426048596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180221) (lf 111060070252556) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564833) (lf 107215269232704) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 7084369471799921393704) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 1004418175557320724) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 6936777493816350752788) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 9003001981259928535060) (lf 1335429)) (node (lf 270353) (lf 963883583041880142) (lf 270353) (lf 270353)) (node (lf 869299194305118368) (lf 927833887450169384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3195211) (lf 114360350015526) (lf 11476770955)) (node (lf 1053937981793255562) (lf 963849490866470928) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 1135009369000722484) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 1004411581171810364) (lf 7584210991) (lf 7584210991))) (node (node (lf 82814444134824463330082835) (lf 878304191582781456) (lf 114362497499206) (lf 82814444134824463330082835)) (node (lf 64325524299813) (lf 963870381587218456) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995625029) (lf 927847083871420480) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 8707664918298619166728) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944730714125) (lf 1116999921246863400) (lf 7748515319844572790844) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 7084387479601361141788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 14966390792) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 7748479264659274694668) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 13959299108) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 119857707090010) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868503918561476612) (lf 9298113868637915480104) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1958119) (lf 1004413778987139114) (lf 1958119) (lf 1958119))) (node (node (lf 86321394720901) (lf 3277149) (lf 7231952432688632627242) (lf 86321394720901)) (node (lf 11068532865973654683660) (lf 1134986279256981520) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 12322920481182758551622) (lf 954876376337989684) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7852679219) (lf 1004417079669555274) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980732527781374738436) (lf 107213658325016) (lf 134156257230956) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 113254932774936) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330785989) (lf 9298276011418640646208) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284664) (lf 7748299120674179547148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730843) (lf 116561319460916) (lf 9003074060844199149628) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 85769423781916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 860285394758287372) (lf 6241820749) (lf 6241820749)) (node (lf 2023615) (lf 8707809035685718540300) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 945857082320945188) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 1134986279256260624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 7084369475098456277038) (lf 127008023109831) (lf 127008023109831)) (node (lf 136354878750888) (lf 14966980688) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13892722831) (lf 3441009) (lf 103366038880306) (lf 13892722831)) (node (lf 1466419) (lf 92364077334552) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 138546787516468) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528305913909) (lf 76974940848136) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 117658683621400) (lf 9002893911361545863218) (lf 5838921751)) (node (lf 35737953558569) (lf 1135023662652096536) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 1135026961187029068) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 6936741460621285212172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615890572) (lf 963877534855512118) (lf 8117504252211544850506) (lf 8117414157133615890572)) (node (lf 8389140541) (lf 7822203205952626606120) (lf 8389140541) (lf 8389140541)) (node (lf 138553297944732) (lf 14966489108) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018049) (lf 7748398204264028389396) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740061028098951421958) (lf 3440961) (lf 990902974870536228) (lf 9740061028098951421958)) (node (lf 12416524455) (lf 864770297587728400) (lf 12416524455) (lf 12416524455)) (node (lf 129207314800843) (lf 9150548926545760272430) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 1004418177570586674) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3416479) (lf 129754720993336) (lf 114908697059465)) (node (lf 31339638579237) (lf 1135002771930857496) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605092925651) (lf 7822284280641524072506) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863588) (lf 1062924286098178056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 7453367412465659838520) (lf 3959660571)) (node (lf 94300641405253634983526424) (lf 8043537106642709839900) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5839167513) (lf 1117010363386036310) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719037) (lf 129751768203276) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564827) (lf 963875884313002048) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 7896026211044618059816) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 9002812830075578630164) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 11408850980) (lf 1335431)) (node (lf 12953329809) (lf 1117005970372755534) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231119008) (lf 92366493548584) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 1004403883113906214) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3490127) (lf 7231925408891845099558) (lf 11476885643)) (node (lf 2885984269) (lf 1134986279256686608) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162629) (lf 963875879145439284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 927831143100301328) (lf 120959835799626) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 102259682131992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 8043735284817523802176) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 8707691939896383438856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 878307492130979886) (lf 7748524327043827548220) (lf 51131384569877)) (node (lf 103916399648923) (lf 837755300114546716) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 1004410478170505224) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889000144529899582) (lf 7674728317161321299980) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 16375513124) (lf 2483200005)) (node (lf 56628540153895) (lf 1135043458626453624) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369674949) (lf 9298122875837170237480) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 14966734898) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771571798154) (lf 3440993) (lf 8117396148228301717546) (lf 85771571798154)) (node (lf 11142328850567594852390) (lf 819740897712504856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405666967755) (lf 963886874261880884) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 1099000918181838922) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371656237060) (lf 13086654488) (lf 7674674294856513683506) (lf 83418980840616371656237060)) (node (lf 135802102669463) (lf 7516815384) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 113257214492748) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 828739301008506892) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638221) (lf 119859854393396) (lf 7748542345840383574084) (lf 103914654638221)) (node (lf 35738222026781) (lf 927827292662120476) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241755165) (lf 1004410478438940684) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 801722100888141844) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 936852081955274788) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7822122127965194256400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712327) (lf 864786791067549742) (lf 1712327) (lf 1712327)) (node (lf 7449960523) (lf 14967079004) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706439) (lf 3539313) (lf 114361155321906) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 92366493253656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583965261) (lf 864791189114060854) (lf 7583965261) (lf 7583965261)) (node (lf 112434676557187077582258228) (lf 666607514057605128) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 13087146008) (lf 8707773027779420438578) (lf 14429642887)) (node (lf 66524279136297) (lf 119854284357656) (lf 66524279136297) (lf 66524279136297)) (node (lf 5839052823) (lf 7896161339924160348238) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658419772) (lf 7674611223571009454092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 1135014320695902262) (lf 8707854109065387671632) (lf 221207)) (node (lf 68723570810909) (lf 864783491727261736) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 1004403881905946644) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342520455) (lf 3547567) (lf 1098992666072973348) (lf 11342520455)) (node (lf 1400875) (lf 963849490866274320) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 954863182198259764) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930637) (lf 860290895269298232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 720655664502898824) (lf 3539325) (lf 111063291478076) (lf 720655664502898824)) (node (lf 33538661834773) (lf 5100699672) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361377491) (lf 1116994970222952506) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748884) (lf 93467615510536) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107389979) (lf 107213658423336) (lf 8707746009480191049784) (lf 6107389979)) (node (lf 136902151184553) (lf 783712102170083356) (lf 136902151184553) (lf 136902151184553)) (node (lf 991317) (lf 9298276025712291807322) (lf 991317) (lf 991317)) (node (lf 139104664527069) (lf 7305712370893166362636) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826967) (lf 107215269527616) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 7822257249148155150376) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1564708) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 9002857866071852417044) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 9002893894868871446548) (lf 90119)) (node (lf 2214830097) (lf 117660831105100) (lf 2214830097) (lf 2214830097)) (node (lf 11806208975238779568160) (lf 7600923341861002149928) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 122608163455012) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3342661) (lf 1099008059235991588) (lf 1138699)) (node (lf 32438747488267) (lf 819734302119346192) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535388921925) (lf 864793387331960884) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554371817700) (lf 1004417078461595704) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155217544) (lf 3506559) (lf 134153036005436) (lf 936836693155217544)) (node (lf 33538930286629) (lf 7516618776) (lf 33538930286629) (lf 33538930286629)) (node (lf 8929206032956583854226) (lf 954868679756578880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 103363220307976) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 107213658619944) (lf 9002947957855609290808) (lf 12550627475)) (node (lf 136352328261800) (lf 954848888547082268) (lf 136352328261800) (lf 136352328261800)) (node (lf 1794139) (lf 122609103093823) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 7305739392490930634764) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3178789) (lf 990885382684229668) (lf 1335443)) (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 680003) (lf 927833889731887144) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1099000915765919782) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140957189) (lf 3342675) (lf 107763548586026) (lf 1140957189)) (node (lf 4093943821) (lf 7896161305839299887120) (lf 4093943821) (lf 4093943821)) (node (lf 59929625468997) (lf 113254932774964) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723052) (lf 1098986074036666436) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161436819) (lf 89619862257680) (lf 129756331606096) (lf 14161436819)) (node (lf 65424633258023) (lf 927847081589604376) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852433477) (lf 9150548936441364922432) (lf 7852433477) (lf 7852433477)) (node (lf 16712130805) (lf 7674728314962298044424) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663780156267462668) (lf 1116999921649516590) (lf 8707773033276978577468) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 864776897878818844) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 8707754992490189996044) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 909824986230177828) (lf 10000375941)) (node (lf 100617059377319) (lf 864770297587499024) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504854511682) (lf 9298275998224501112872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2040039) (lf 13154902084) (lf 2040039) (lf 2040039))) (node (node (lf 5301739535) (lf 3162467) (lf 9002902914162754109482) (lf 5301739535)) (node (lf 131403384971407) (lf 963856087935844376) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 981902372551442484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 1098993765584617535) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558702747794) (lf 105564055535640) (lf 7674692309255023198258) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 113257214492696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1117009263874179148) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315739) (lf 936825693676011532) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 138551552344116) (lf 8117513256112264724548) (lf 121508719730837)) (node (lf 4094124061) (lf 9298113862040845713436) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766869) (lf 1062972117002059788) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056889) (lf 945837291111481364) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 990899676335603748) (lf 13356032135)) (node (lf 31338833158153) (lf 7822176171160722800656) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362498449544) (lf 954858784151928878) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906726091) (lf 1004403883919212594) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3375481) (lf 103366441533496) (lf 44531361898505)) (node (lf 133603213598867) (lf 864786790262095896) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027440272) (lf 100063074943030) (lf 14027440272) (lf 14027440272)) (node (lf 136905641320661) (lf 9002677715489687502856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677893641) (lf 107212853116956) (lf 8707854092572713254962) (lf 1677893641)) (node (lf 31339638497305) (lf 6420223628153316507676) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553951430) (lf 1117005965339525198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245789) (lf 103363488743436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 1116994973108994106) (lf 1319067) (lf 1319067)) (node (lf 139101174472861) (lf 92366493351976) (lf 139101174472861) (lf 139101174472861)) (node (lf 876645) (lf 1004413777510744084) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 8117513229723985657876) (lf 1106053)) (node (lf 4362346521) (lf 136352529055820) (lf 4362346521) (lf 4362346521)) (node (lf 11806492703664705568800) (lf 864783494948585512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 122609505796132) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3293511) (lf 103365233573926) (lf 5033517067)) (node (lf 129205167022219) (lf 9298023783451228373008) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688581) (lf 981886979388424244) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913375460) (lf 1098983324787834936) (lf 16913375460) (lf 16913375460))) (node (node (lf 5570224147) (lf 756694357259911184) (lf 120959433146436) (lf 5570224147)) (node (lf 64325255864357) (lf 100060658843672) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933445) (lf 1135012667535753280) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 129751499767816) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 963877533915988008) (lf 7305793462074738245692) (lf 14698373275)) (node (lf 32439015923739) (lf 1134992876326256668) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765561280206010400794) (lf 122604673597448) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445872510601273245884) (lf 7231970430594467725324) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 872488965) (lf 3326245) (lf 13153894436) (lf 872488965)) (node (lf 3557105701) (lf 1117010366271782998) (lf 3557105701) (lf 3557105701)) (node (lf 1728707) (lf 8043735271623384268840) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 860288695306485802) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167620109) (lf 3391835) (lf 129753781469226) (lf 5167620109)) (node (lf 1351112876378849292) (lf 9298122862643030704144) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1695823) (lf 7516815412) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706640) (lf 1004418178912763974) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 134154512400466) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 105560632983576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 9298140903429819285568) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283577) (lf 81373255860236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230805) (lf 13086851124) (lf 9002956967253887303740) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 954848888547278876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369947) (lf 1004396184787566604) (lf 8389369947) (lf 8389369947)) (node (lf 2056383) (lf 8117477196528920117260) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3506479) (lf 1098976173398310948) (lf 1105927)) (node (lf 100617059360903) (lf 963849490866044944) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430101703) (lf 954858784151732270) (lf 14430101703) (lf 14430101703)) (node (lf 16711983273) (lf 13557555274) (lf 16711983273) (lf 16711983273))) (node (node (lf 9731956875) (lf 3285391) (lf 9002956957358282653738) (lf 9731956875)) (node (lf 1071961176664260750) (lf 819747494782369816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 1117012562409111604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 113262784528408) (lf 7453367409167124955186) (lf 1237015)) (node (lf 31339772813353) (lf 981901273039798296) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098995421161226388) (lf 1117010363385823308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846119099) (lf 6567788564747913576460) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939732) (lf 954863187500105782) (lf 9003002007648207601732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 9298140883638609985564) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553297944788) (lf 860280997248581652) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056833) (lf 93468420816916) (lf 1056833) (lf 1056833)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 945864778902454308) (lf 9739988966106397196292)) (node (lf 1333096278779019272) (lf 9297915697060171284496) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 99739700883462732043010058) (lf 954858786031042606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 1004411580500721714) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512712200) (lf 3219847) (lf 114361557975096) (lf 10035389081661512712200)) (node (lf 1089973376418857106) (lf 963865983540641816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438002440724053245970) (lf 9150539923744552026166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205973) (lf 828737101985251336) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3825410057) (lf 107212853313564) (lf 7674692312553558081592) (lf 3825410057)) (node (lf 66524816023593) (lf 7600815248872875294748) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 9298140914424935563348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 114358605185036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 1135012671898730652) (lf 819747496258879528) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 990896931314827284) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 11140382756) (lf 1597573)) (node (lf 532513) (lf 981897979403911246) (lf 532513) (lf 532513)) (node (lf 1153027620231151800) (lf 954855485617045544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1004396186532397094) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3359055) (lf 120957419880486) (lf 13624254603)) (node (lf 1053944578863022218) (lf 981863889644388368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 105558217064500) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 1004413780195098684) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 120959567364166) (lf 10134659219)) (node (lf 64325524299797) (lf 100063074762776) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045651) (lf 9150512907644345892928) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 9002812823478508863496) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025421) (lf 1134999476013858856) (lf 8117450201319434911804) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 837755297698627612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 1004400582565707784) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 8117414146134136815628) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 14093533220) (lf 1409392645)) (node (lf 1368103) (lf 1117012567442522202) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 8043744278822639026216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2023655) (lf 1004418177033715754) (lf 2023655) (lf 2023655))) (node (node (lf 702640716170477700) (lf 3318163) (lf 7305739408983605051434) (lf 702640716170477700)) (node (lf 1351139265865875468) (lf 9298275985030361579536) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12322920481182758551566) (lf 963883575726948404) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8255332435) (lf 1004418179181199434) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840616371656237074) (lf 107214061027352) (lf 6936804531906789441586) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 116553870311448) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206611) (lf 954876376337989708) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 117658683621428) (lf 7453376426261984362564) (lf 88521223348365)) (node (lf 1548349) (lf 1116978477548535836) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1004400582834143244) (lf 8389369941) (lf 8389369941)) (node (lf 1958111) (lf 9002956940865608237068) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 1062950674377408548) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 6198808649475800924176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 7822239238048180518958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 14094426194) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3457393) (lf 107764085456946) (lf 11745222795)) (node (lf 32439284441139) (lf 927833887449874456) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1135043453861691444) (lf 7583965263) (lf 7583965263)) (node (lf 68727329300533) (lf 6789032397843495747592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159251) (lf 117660831105048) (lf 7453376416366379712562) (lf 12282159251)) (node (lf 35737953558553) (lf 117655261069336) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839151175) (lf 136347495825484) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366077) (lf 7231889365801174908940) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 100066497790006) (lf 8707800062571324244042) (lf 270363)) (node (lf 68723839311901) (lf 783718701655769128) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 860285395295158292) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304157634752) (lf 97866467393556) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 9740061028098951421956) (lf 3473729) (lf 1062960569982205988) (lf 9740061028098951421956)) (node (lf 11342766217) (lf 79169937899536) (lf 11342766217) (lf 11342766217)) (node (lf 120410416439435) (lf 837769590141796404) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 3441021) (lf 134152767569976) (lf 88520417976457)) (node (lf 31339638579221) (lf 100059182432280) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211795902611) (lf 864793390553235514) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 1098953083654012936) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107144219) (lf 107212853608476) (lf 7674728341350577111096) (lf 6107144219)) (node (lf 106115288719529) (lf 756690506821730332) (lf 106115288719529) (lf 106115288719529)) (node (lf 991319) (lf 1135024762163953750) (lf 991319) (lf 991319)) (node (lf 141304224653533) (lf 134149814779916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826971) (lf 963877535526600768) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 819747498674798632) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 6936804515414115024916) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 846770192460890148) (lf 1597575)) (node (lf 105563922071696) (lf 1135020366734786638) (lf 105563922071696) (lf 105563922071696)) (node (lf 1597507) (lf 1116985074618302504) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1004410480183771174) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624369291) (lf 3539279) (lf 7453286337776762372134) (lf 13624369291)) (node (lf 7315218469) (lf 7822347307946563190800) (lf 7315218469) (lf 7315218469)) (node (lf 44535388872717) (lf 981890277923356724) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 129755928952906) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 954865381221548056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 954868681635692608) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 9002839845076273135624) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 95668450983982) (lf 9002902924058358759484) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 9297996768450533867548) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 7748515293456293724172) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 828760191729549348) (lf 4630683653)) (node (lf 30239724199943) (lf 702640708586242064) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295801989) (lf 981877085260431400) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 12819300408) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771370446980) (lf 3473761) (lf 7674692304856976687146) (lf 85771370446980)) (node (lf 11142328850567594852366) (lf 864776894657298456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912858300559) (lf 981901273039798324) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 1004418179583852624) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 100066497314840) (lf 7748461271151486107698) (lf 117108525670547)) (node (lf 100617327796375) (lf 136347495530520) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 1117005965339246668) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599027) (lf 846753699786424332) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682637) (lf 10939662388) (lf 8117477227315245695044) (lf 121506840682637)) (node (lf 68723839311931) (lf 9150512887853136592924) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369885) (lf 1004411577950584844) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 828743699055018004) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 990895278289027108) (lf 11208351879)) (node (lf 1384489) (lf 9150287701274697891856) (lf 1384489) (lf 1384489)) (node (lf 1630345) (lf 7600923345159537033262) (lf 1630345) (lf 1630345)) (node (lf 8255266891) (lf 15839256684) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 3178869) (lf 115460666966066) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 1116985074618007576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448785) (lf 7822284278442500816950) (lf 5436448785) (lf 5436448785)) (node (lf 112434528969722038816768052) (lf 81372987424776) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 136350381572120) (lf 9002920932959310135346) (lf 14429905047)) (node (lf 66524279136281) (lf 1135026961187029016) (lf 66524279136281) (lf 66524279136281)) (node (lf 65426781003847) (lf 954876378217087054) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 7748398199865981878284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 878307492936286266) (lf 9003074071839315427408) (lf 221199)) (node (lf 8389107741) (lf 92364077432872) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 1004406080929234964) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 111060607123476) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92918464454789) (lf 3178821) (lf 1062964968028782628) (lf 92918464454789)) (node (lf 3959808043) (lf 79172353818640) (lf 3959808043) (lf 3959808043)) (node (lf 981897982089117834) (lf 963870381587218484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389533805) (lf 1004406083345154104) (lf 8389533805) (lf 8389533805))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 114361826410556) (lf 7674566190327676371080)) (node (lf 64325524299827) (lf 113254932578328) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953375891) (lf 7822347331036307374138) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 6789167505832317108232) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 819747502097350696) (lf 9002893914660080746552) (lf 10537361555)) (node (lf 105565532897448) (lf 7822203199355556839452) (lf 105565532897448) (lf 105565532897448)) (node (lf 696345) (lf 1135043453861691504) (lf 696345) (lf 696345)) (node (lf 139104664527037) (lf 7453286323483111211020) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564815) (lf 1116998271643877440) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 7896044225443127574568) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1826852) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7453367392674450538516) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p36576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471a990c20b118a068c40dc87d10354c7e3a283ae91d323ac474531d8c7619528f0c05b008a02128e7d015239e14748f0531b8f421ea43c25319884200fc09c92db087114163658504a62f10bc214854ea62b177438b84510ad94c4e8898fe90a3a44ba282c1270a094c464ca896100da24b2987c603003e096a1d8c3ff07614c3608e8506a617005c00f8084a613006c042530780b6096a982c5db0bba1402981c6430c7e1eea16ec22705b94c061568f38a5ff10bc08e8504a5fb1d141d852fb8fa6106297cc42f0a091fce45b87f2a4f308a431d8256914703141fc86950f96138c93c86ad108f228c42352f7818a0b021d9c3ff07654bd61ff874507654bce0c181d0a5e319cc050829685a3100c16852ef87fa086c20a52ed9ea63d9c1518f74a5d71a7c34d86129f73155c2c24435884210d27d7c353167d3e867d792eb1f4212447dc52eb9f5e4bac2478fa2a5d712547d7cfb11f5e129c7cd52e99fb2059c7824eff9dfe059c7e852e799c64b9c9748c7906e2320a974c35706be328a973cce316122bdc1ac8afaa5cb1efc3af51cd892e124c8e652e380764b7a970c6f70d7e152a96fc6170875221645b8884901b22dc40652dd8c4e1dfc37a52db910e203e437880ea5b3129c2548eda8ea317fc3008750a37719148dd52d78266068a96ac6210c764a22969c7d30f154b4645f92cf91b2235c35652cd8d2a0fec06282bea5971efc39c867d0b661d8435592c991e623d446952c781a6040a962c3e725871f4c20d440d8f820fd410b83d508194b0634a867f0d554afe3e1840aa57b1f2c27185e2a577087420d52b98842127430b8436a56f041c40352b5a5121f443dd52b38856177c2ee8456a5631cac39987ba90a3059c2958138820f23b44284101820e07ac08052af82ce3f72956c0d501fd4aae955861d0c324742955d0690c2a41aa848d02f04c64242954c6130dca1a12953c1270a110cb61fc832c91031fbc44052a58ae215e459b526987ea49a2951c035086d4a8619991baa53f15c42bc8b54a53b025c23f529b830a060423f52998bba1a3c015817f04052a4627184d715214a5e4808846a52b059c949cfbb04c63f2a0d0c5e303424a4645d928f91ea2052946c7cb0d2612e4356928b9146225a944c7410e7e184a906c21d23af034c08240c1a06a42541318f0a817b02f400880c084b308a412c51c5812e12028ddc22924193eae8938491223510761fe87d506f210727cecfab238a3e748dd4fab9f56124c2488fb29f57475c2558faaa50f19bc240847d00461d1c309528587fa1072941c6230dda1952940c6230e62195293fc1df01d549f60bb85929f3b12642488f9ca4f71a5435652798d2a08e416044cb8bbe037c2655277812e120a93ac74709f2168a939c62124e3199c344526f842e49a4936c5e310f2230646188c0a4d708740825269842e103a933c3f904721a5416081e1065d499602392250055498e39e817d072d49862ed83ff0e9e1eea92fc6ed0f114976365812705d9496e069821d01f9075635d86130e1a1be20e9c1d303ce075292cc3050a66042c09d525786da0d6c66e52558c660154226525380e2494641487ef91de1fba927c0470285493608d924b808e070c0a152498fb621fa923c7830d1549161d08202a48706f407b80b6a4830c5491fc7570dc148f638d815f0689224e44988ed10fd48ee364874f05dd48e628f810d027548de38d815f0ad548d609d92339056202e467880aa4631c9c39687baa45f07ac0f482d10f620d1a0a6c7430b45051e0a68013028d48b604a80b6a44f10b4913522b8c7609d419c806304b548a69128142a44f19cc0508480a43f1d341d74005800a000c90f52258232045c10144cb8d42132a911c403059d48862ef86a1099d1e3e15190268f1b1e343cf878ea40308b4900521f8d6a0b7241ac5df09951f9e3f38834911f22dc447521b8f3a1ab447f88a392022342444c8ed11251f6e3ed8888912b10a490d47dd8fba2252445c495221d1f863f088a28fbb1f74445521d88b6445290dc62b0a8e1102165c403059520c64768830a433084426f806d242f178c90ac0ef242722fc3ffc8d90ffd1a3e0ac815d00551a2e34785f70d1548460ad81570055106e1fe841aa41f1d0c0c285a2a41b019c12d520b87c2086c20d41e383c6077c39d83990ec21fae432890111e11fa61fa840c8dfb1a5426e87cb018a08542f188b9117e1fac3f488ad0ffe235c2c980eb09321aaa03fc11b05d901e603c807f00551bde37e85f90ded338e9058ce306d60d4c5864ce3a416338c1a88b30a4170d941a68363163148267a982ab215d481e79c903b054a4072902c2ab1eed480e2bf857d0ae22d6267ac3c119e9480608d86c105d947fe0f481f103a147f659f85791a9d47ee0c08185090547de0f581f303a147c61998380a287450c8f891f720c20bd48a55143a2860c2c1798307209d47ce8f9830b060e40f28fcc7a70f3e060c1d851f785f20c3c82051f5a05a0c0c86a4a09891e162450451f1a3e2450e8a182ff062a40fa8a1d05905f6450a8f9d02b062a43da8f8d051226e0c0c8b951ef80be018c10151ed809211028f5c047029547a62878521201d3cb6210852908693b3e8f48ecf005e00cc7964ecfa3d23b7401c8ecea3d300c401b803d1da1479e15682a31ea5479615182a92039) (ReplayFast.packedGroup 6 0x1abe22784cd0f6215b2354c6af0f261aa29d0c20b0bc54e36104939c8d4b32c466983b70f9613743528cd7271a2e341f38ca3042e4e442d685b5199e330c2ed8ccba41e13cc665857916114e361db820b0b7a178c9c888bb19464a3c9c646a589ba1f2c1db867d0b761a942f1939f84222c22352c8bb117e233c46b87610f2e1a929cec7cd0fd14e6e4008878a7331774279920ea72f034c91153958f9e1fa29c9d2bd252206929c8c7cf24da1fa29c7c0c7096d4e361f18c93015e4e2e0ba81a4a713443c24f8f72a70f025c05f5385893a3da29c1c1a52522178a9c0c7430b494dfe43d88dca6fb1f6443f537b815e1a0415b537983be0e629bbc6930d594dd63509222a64f1a5c1605313a64e4c4a41dc83b11b94dce076937190061ab29b7c0ef0ffe205a9b6c7e111054dae39c8590a6d31d849b3c8cf11754d9695e921301d94d8e87a90a3054a3d929a8c185199d4cfe3f288b8a65f01b405480eea603086c9425217842a137c0569216a5ef015c02c82028fc71f8c41052e38c42195290ac4e3242a4af296fc1e511954b5607586ab1007200c46e52c18032021295fc61b267d17ce46685f2a553188498e52a3889e15b2946c0c701d94a1e817861b207949be06b82caa4bf235c3555259824e1b2c177524388064cba920c62725511bf62d686fc859f08a4167522f84524d420d0c20b034121460188850a39b1efc9604f2d8c3a4902483c3f524dd241626b928c920712648e6490189564b8a47fc2a9260123d61fd92f691e708a496a48ef87ea4afa476c42125bd23ae21092a291c307b491748d98086490a461c42d250d22de01f925891671f4492f440f87ea103a15fc3fb057d111e2118446889b108c226432f87f20cba122c2230489090e111824285830fec16042bb87f60aea238c42508e10cc61fc833086570fe4195432987f20ca21cac3f707290af61fd82bc846b088411a42e1844e0b8216fc22705bd0b6e11382da88170fd4205440987ea1022203c3f5080d10de210843690fb00fc7964433884210ca21dc421087513be21384ee8893108c224444b8846112a275c42709d513b621384ec900b21f4402487b90fa21ea422c87d108920ee43e883a900721f440141e59186079240cc8c310312276461889c90df230c459480191862002006c86f001920be437882e8fef21bc3fb47f590de1fd23f1c8b70fc5229645b88a491af236446b489b91b2226a426c8d91099210e46c884290af23ac42b411591ea0452467c8f511e522be47a88ae90cf23d4433485591ea215241fc8f5107d231e48088c68fcb24043f248ad920222b244bc901112d2196480886490b3240442c48cd919e238245ac8cf116922ae46788aa90c7233c43148a991de22a2412c8ed10491f6647687d8914323b4450479d92061e72465c9070f392326482879c918f23fc3ce45f3919217ca412c8c70be5208e46685f29043232c2f941e59046079240ec82103c9201641281e48fcb20740f24115900a0452006c7e500191f8e3f1800c8fbf1f7c00647d98fb2003240ac20b0bc622ec47a881502ea068c479873b0ebe22e44808865060a0e5a9b0c04b0a8611021c9c3f707250e5e1fb839687330fdc1cc446f884a11ba239c42508e513c621384f0a3d314a48f4533388524cca998c5db26614c7e1ff931e829b176c0a652fb87fa4bea983c229260d47b621491eca5fb0ffc97e530d885e4c32950c64525414af610a92bca4d31f3c934535f843a4b1a94dc42d25354a76216929ca54f1b2c9535277885a49da91dc22d2475498e1fb9262a38b10b48e252558846495293ac5db24e9487e1ff921ea41f172c90742cd88060b32169c40305a5133e2ef84ce852308ac148429584560a52149c22b05254cb621691ec8b3f176c2cf444188521102242c42d090911fe216847e88fb10b423e407f845a01fa264c5df0991131e2ef84c6899b177c266434388020d0a1a3c401068d0d2620083488a0310bc28043b587fe0ed21d7c3ff075d0eb61ff83ac84b708a412d42578452095a12ec22904b90a5e115829685d308b417442ed845a0bb2284c42f0a11140e217850284ab08a412a456f8bba15ba2b6c5dd0ad915ae2ee856a868b10041a2520b87fe482a178c22d05e10bae11682ea85df08b4177429984560a6222bc42b08ad12062168480890710b42414507885e141a2b3c5dd0acd15a62ee8568882f0ff420b441987fa106220ac3fd0829169e2ed85a68b47176c2d145a18bb616822d2c5db0b4947ee21691faa61f10ac9965305885e4c12978c22b25e11846308930ea58b086c96252378bba48da92ec22d24b948f6200923ca45708a4915535d809622529adc6230de94d6681e8533205d4ade08582dd256e04ea9abc10526ab017c12c5353814a03f2408c8eb10210b3e12a825b0c7e0b3a9a8c63b04b54d3e08e814aa69b0b2c06d80d30109207e40f81e4a69700fc21c534982764d1e96d8438a68b188c32a93438c021bd241cc8eb10712176475885ca6834cec36f533f8dbe4cf621c933b910a238a99cc10b263120de94b8836a66f086c20d5335901a238a999c62908814cc60c6814ca65f1eec1648202a65b019c3228456a657036c06b802a8873108421c53298c06007c12c4a9189ba2a42993c5110a56149c8004505885e1412992c209077a05d40d153238a3e)) (q (ReplayFast.packedGroup 6 0x16ec2de85ad179d51e6a3c868116c551f62798566a8f71a045a054798d0619fc59e54778b7616f42da8bc6a8eb003c00c80bea8e7083c1e887c306c6102aa38c3ff0306080a9e4c1830765271614a86991389359e9e48ab3a8ba137426b8d3e954b2a9455984d91acd2a9627184d7154951be35080df09994cee99d86daa8db0a746fe546ba05a3d9c14e90a4a85b0554a16539584fe0eec39e817d272a0e644338872a8d30254a3353c989a2516410c93c8a8cf19a414a54658d2a0eec13f82b3107a210c94b8877057e076c9ce5463852a026404a8102a81b0f94a065461842e4e52a2fc17d10ca0e62a2ecd5709a6359aa2cd4591566137454d545b83064bf2a2cc4df09c6355aa2bc6c10df151560548f38a83b1cf4a0e541fa83e06929f9c5c30cfa1efc10584dd27e24fcc9d853e1840e1efc05593e0a4ff081c400881924fd514e063820709b251469f89213a42603aaa03c7cb042a501a3ffc7ff01d5513e02180b6a89b13cc2b5536fa6de067aa1ed43d03120ba2a25c051048950be350942ea8930b2c0fc8348a87b4974a1e82eaa88f19c414b544583ba0e62a21c7390ec15106a0f81a2a87f0c0c788543d8d92168aa1dc2d724c550e616b8396a86f046c174543582be15b2a19c5b72831078e13f81e2a7631f049d85431885e10b42d0542f81be0b42a0ec27f259a50741cc542d8e120cb2a15c4cb25e23eaaa14c8b90bc5509e00d8142913f1b640999014900b201444f47fd8ffa05c2a12c377250a508e3d087a3273d508640d81a4a83f2064436541d90ce2122a0cc67f09c61f0495e936927e722fc3cb925ea45b011c91648158b7e20529e7c3f710ca1f941cb814f05aa0d129c8c247059a0b2c3d89390a73f091c168939183f20d1a9bac4f3246d3eae06f937499af1e5c3b04cd380924cca651c04525ee00aa649c045171b4bdc0424b0983e60412540c3d32831271633988348d4b1a949e78cd29387085c9c846a595022e3410c8b090d4a27144e18e551ca643fc7d58ca307aa0eec66b8c9303061d141d892f5273e02cc05a93f3052a034c082820325ee047c015539f8e8a060c1d8821902024bcc0e585cd008a46ae08d81489f571a945848a8125864e7a658cfab22152fa62fb86070df123f614a82910ce623f25c6ccb1171a2a0458486a525862fa487f4cb1971a2c243528cd719620f7c341868b2355320e2f192131905506e45788baa8331fa40d29417903221e2a0ac0c701d52a065848a8119461a9487f83d3171a0eec649818307aa335c97a93f319a632c434093f7224d50469ec8438a80f1a4c06392d4a7e719a49f5d127055240d29f0c67d18a12a065848a81258a4e7e66b8cd30cfe4f82540cb8d15022c2405480bd1edd093e12782e300554a6646085e2a43305fc0c08078999f02d494c4cbb82ea4faa584d39f1612334c65893f3171a504465187cb0d4a1a04a038cd719762c2410c86a5138a270c46d88dd118221ec2f193950b5a48641dd8ccf016602d40798c930bb60614907874307fe080c1d8921124b9504e0bf8181005548663529218a7e7504465185bd27e548662d485ad243150465849411171a1f2c9628cd70b7619f42f188bf11ae32ee355869309ca32eaa08c7cb0b7a178c45d88bf119e235c35292c319ae19f4355879707be1d829f5c3cb27d54b0e10e92c2903b06140e847ff8ffe2072a07c8af113150360c192f4a81705fc09f81cea8131e843d4878aa80f1d4c1ea94058d164412a01cf731ed2123c7b65401892644429ffc7130f754ff62358cc38d2e12da362c6c50f752c265408b0919a632c427385df27fa16ec2da85ad1986335a9fec68127f74af49eed3dd117d4fe633493f78c421a22665c21b25e5330e6618ccb199d4fd69fa84a9092e44229fad10f092644729a8c671053148669a881d098a3031434a92d497d30f4c6514b0998a22fa46588b8d0b7a2a040558cd30f96486458453f387a64e42641c0c501d531466588b8d0b7a2a041038cd309ce314465183d3278931469f98cd70d4a1f4c20d8417161207ac1a58377190605442de92bd117e235c3ff88bd10ba1f2c055820701d6031462886a105a208dc197879b0d594fce2de92bd117e1ffc45d928f0156081c1ef927ea7e316fc3e085e2a7df1eac1d953ed82ea4fae39d8398a7d319a414953e78f861fa43b093e5919e21ca9f1c213015a4f029f0c68b224d4f7e43b93dd91ae1aa29b4c7cb26d24af29ebc0a927ad4f6e16582d10d360a5a3fec8110ff94f664178886a7af031413f80eb259a4f5694b87f8a7a71cf42358592a7a348441a353cf89ba32c29e6c5bf27254f2e3a785a6a793020c9db53938416138c05492bd272622fc0ef87ff01d54f1e2d385a509e617629e2c4e327214e3e349938ea787011c05c53c18fd24e6c07553bd8e924ef29dfc0d102094ef60c382e707694eee9bf86aa91fb063c2d2481b903623f29dcc08302014ede06a81049ebb0aac7ae53b580b60962844c29f21114ece3e085bb0d064ec69b485e2a4ff49fc0d253af8c7609629d6d39b0fd14eae0c285a4a75307cc07f53a78e72164a9d2c77f0aa54e4e1059392a6f3085406386930d56236c400889d01da12e4035844308cd473639d91cd0d2a09fc468929710ca4de415f41e38e761d840f188f1252e0afa9d1c18f0e9e16923c9c44f0991) (q (ReplayFast.packedGroup 6 0xff41f742879cbe541cab842418dda0e02043c0871c8d08fe30e86b5046a0b740838826810f09046fe8d89050e369c2948d891b6a08fc6d6810b0602187c02084211c320ffc200840318fa323462782d9047208d4413882f010d08fe08583010a5238641ff8401080631f4646823f189d0a1e1438521050e14a46f783ed0a4e37d2143cc771c76375c6e98df1050e375c73142878216187c02084211c32088c1ff84030d6a504411a8eb9047608f411c8c5b05060a143f1423f850e08fa6f8c303060237d26ebc3ff07fa375c73b829f07d61dfc6f84e77811e3864201829f1cee0c040858eb9189e08fe30f80410842088c11c823f2a653ae61ff84010806336413f8c569cef0ffc1fe94d71ced375e6eb94f5053e3ae2a7ac3ff07fa535a6ebc29f1cbe1dfc6eb4c49822631221f6c3ff07fa07243c083ec98931ae427842418482390a411c77d0c4e1bea120cdfd18923712043ce1904460ffc2018241047e208c3ec8657010e0a626e2c29b055236b4a828dc4989337f46c48c491c8d375e313950c9b9f0a6c63bd5071c5131261ff8c491b9e375c17d8c8d071631da6e7c3ff07fa0c4c64683bb1935312662485291bad3126624852918ef541c6e74c4985f60e2c1ff840118ee38641918e3f07fe100463b8e190806312411c94f517b554fe25388ec8de717dc30386f29d9322040394e6b8bda0b726c4cdfd05aa362430f861d1cd536266c48db107fe10041748e8f8026008405d4e89803202ea6f5c0131bc7008405c4ddb88724db42774d899c8e0104ab9950f1c3236241a582611bc637aca978df52ad2146c3598235105623346ed4de39b12391c2948e1900820984186953e9bb71b7c38f95569b471e0c3464d899c8e55ccabd80411b12376c6d18533063254fa6d1d52f01c6543c70c8ec91b461474abe4ddb9b120104a8783ff0802376c7448de329fe3a3a6edd50f2a5e07ec3da82790ad6153c6ed4de3863255dc11a4ddb8a5230b42bc8ad89b13543c0fd87b51bd6376ca978df50a3655fc6c482790ad6153c616845f1bc555fea878deb2a5e37d428d80e31c3255f6028955eaaf7097cabcc40107fa0dfc71f55778d66147c0868827105a20ac450880d119a13bc09c857b0dbd48fe28f86b3247d55d62bd84eeaae70ffc200943695cb0d641b88ae4aae30a7c714556f82d204e23eec7dd08e155b635f92f8aad7043409c5569861e0c646ed55678a8e0522a9dd53b046955960e180beaac705bcaa55561838a02faaafc03508722204038555d8c360c3caadc0412a7d55664478820aaaf10041fe92e6aa370ffc20084030526546c14855558bfe1a12aa9c1c7028955463038684aa9f199c8e2554d8c4e1df437954d3a9a62f6299cc5332671552e0298072aa9300f40b282672971551e34295458c0e1bd2aa1c6bf023a14fc97c5541801e006c0a4553fa82208d2a9ec3ff0802100c753c2eb05d2180400d825c9cd70ffc2008ea729fe39aaa9dc82d110a10daa42c67301420a628fed1fd290a2ce2a9cd1fd0b062ce2a9bc66108e154d659f951daa3a33a26f1cdeb0aae378aa99c7d9104e08d28fec5550aee47f2a98c589176554761ab835f1a193866a8e8e18aa5f0ffc20094feaa5b13bca95c7e111191bf60be873d0df954a630e8303046949469288072955b2ab42bc8a52aa4f155c5ac5525819a0792a91ca4506b2291aa90c16700e5547e3f68072aa3b100420183fd24f209d432992e71c7d546e2ff801904b954663339276aa2f006405c551582de01caa88c62526c112ee25d922687df1e0c0e483ee98ab18aca884ae798aa0d7c57355138d7e1bcaa88c54123d9543e1ff8401024e1b2c178550d8cce1a12a85c62523d95426698835f19c1541e1ff840329d554161ff840327d1540e09c93350dbd54060e183e8a9ff1b041754c95877a3252a7ec1c5028d53ee0108148a9f310041fe8380a9ef1004a7ac3fd0ca60e02a79c6bf29e3188c37c54ef838a47aaa76c77d0ded0efe5c18b81077e2e3aa75c095052153a6029844ca46700f409c92330469539e35c811309dd539620083fd0ca64b9aa71c0450a7e538608e8148a9bf1e9c3da8734a9bb1b7ca6dc8cd1055536635a86dea9af1dfc1f554d58d7e4c32a69d4d306aa0d6c57d54d3959a0d5c5ee54d188020ff41bf54cf8802100c02d8254a99b0f4447743f787ee1cec46354cb90b221c2a64c7cd2783084c9e054c7845608a416646c58d921b12a62c70305ae0d4c19554c38e761d82a60c6e90de24baaa5fc6690d09330e0668cc2a97b230443785e303ae164aa5dc03304ce187418794b980e6494411a54b780a200d403994b5910210d2a59c18f0e9e168aa58c7d10dda1cd2a57c0cf01a200aa9cdd39b081d52b60ba873b072d52ae38c8348a9531f042d785e2a94f16b423584d323a9505610a84d92829529610e94a386fa525aa50c2d127b61e8c90553ed87be09fc9f6549f90ba21a2a4ec8670f39526e570867f15b9526630f84388ec74d9c3b154978faa4a12a0fc1750796507c9f64d798b0615e46bc54958d1e15b240bc8d7102d499604a822b24c9524e04a80bea9230d7c0a88703065d523e7b282ab205552360578f74a91719fc9d854898cfe1d8aa43c15f0add476e39c93b0a37f3e8448191bf0956476aa42c58323f9520e0928121040552062bb8ac6a8ff) (ReplayFast.packedGroup 6 0x41d2b42c03500e25a0e44088eaad03034c165525fa4be22fab3fd67f2d020d941b18b60ad031a941b88b06acff34c4650836b165d59f6069967b84320412b3cc095017510960468424acef1394351567583ce07cc07e526f8d4649bc2405673808602eab38c219039559be60e8683188959b625e91c4acd7086407e55e78216588a212c2270849093e116824ea65f081c99755498c2a579a6d3c03b1b4d48fe18b923e847f0c0c11f51db8b5e476aa44c30d2a91501e3df9488a7c3136ca0351cd89c24f8244fc3c9239917062e0889e902b0f1440a56698a4e5962b25c6172c95591631a9644ac670854b19560d807a5832acac03b2b2954961fd9524a7fb03349fe53d382fa4f4a9e6c3df27994f1610a93c4accb187cb32564382b6590a9c6c3d327194c16285930487df01041f754ad879652b29f8c20b27e124062108900accf1f3c20454d58a7e5352907c5db241d59960208436acc7079c0f98102acc308b4115965f87d60fcc0c183b4acbb01249c355b58a3e56d2b2dc5290871596630d8438acaf16542415655a7b60a42a1ac71b2869594e31a86370f7559362e4964caca31c0c196564f812a0244911564d89e65922b25c491086559260c285a2ac8f07c40f481ccac8b198c310861280c301841015643849a0d1ab20c21901a2080a91ac10b24694026b20830306024022b20cff106324562b1fce1904c6364ab1ec6c505dd255e2ef80d5040525564aa89570c2554e638f9538945f15e4517563bac76129c24891a4ac77465c24a9190ac7358e4b1d8c9b025a2ca2b1dc133025e2beab1ccabf170604c45d2431f85ae0c7ab1bc6730142172c24156358d32184ab19c0c509c6484c95e4a8184161f3c54049078f9e241ab18c67f0f7e1aaab17c0c709b61a4c25c562d812a0a5ab15c7a30f561e12b14c21b083156263499588a60b144c29585291d524c1475156278416068ab12c20b034956d601e83192b69588e35a82dcac430c641828e009a9717742ed85bd0b62352a5e4c5dd0bb62ec42d68bc89bb701046ed561f914213bab0ec55729cd586e085830126311e662c887990fc9586635f8508ac2f1b0437a5235807a48d411a4daf853e36bab0ac39b0521584e2ef96119846135c618560fa5b604eab06c30d0469582e6af84d9155158261cd9222abaf17742ef95d6ac0f0f943c4458d8bba177c2c656058c5647b2b01c1c3278555be08685132add580628f86dea9b7536c11a55ff8af232f2afec03d027157ee37685d4abf307142e84e1d8bba177c741930f1c3957de1399306abeb181c2fc868cabe7025414a55f1838647aaaf7d5ef05ea0c1c73455ef9cfe0bec73355ed8fea2242a08c515091e5042a5cc051297157ae2bb8583160557a619982eaa42b085490a4d7d8b5a35f229bc5372609579e3aa86daabcb1b546b955e38042050a71cc2ab053a38e2af0c11b0285577e3c185d4abbb12c4adb45d383261d4c2e955db808a4c240a455ab838e176c2a295aaabb319a414b45038a72140aaebcdf9261e382aaddc6c10a8a208aabbc5db0a8256ecabb55d58af22a82ae9c7810df557462d88bb6900b201425b458d9c3e4c3c74e4425884a572c08987de8b1716342c592deab9f17742ef8e27261e3acaae6c5dd0bb65602999c04b2665572e2c48c48ab931b04ae3c11b05dd57162c48d4b2b8715e459d4def8d8237baae0c5db0bbe4a72adfc5db0efa1752abbcc5503de07dc2ed935d2aed56f62bf8d5cab771e042e755b988360dfaadbc0550c66112aadac6b3266a48e26b2c5831ac91f7e3f087deab4b064cad255558bea5552ad9cb850b6232b2abdc5db2af556c63149360ab5f36b444355ad8bb6177c0508673090956ae3c085d2ab531b041774427806e0434213851d2b162402ad3c5db2b4b1d4c2ea55a389a6135c59e55a1966a13745a3559f8bbe2d0c26b8b50ab3b233c3ae559b87360faaaccc5dd0bb64a9aacbc39b07d15656254843aab27106c1c05335a66a1b82ac8d28519c5563e2ee85db1a9616bc6a8558d8bba2d32968d2d10bc5562e96d81349a73071405e4aa18bba177c69c8a9509a62a8269cc5dd0bbe136426f8d38a59f4b3c20755898f96138c96892bca93b1cf4a4e943aa59f4b3c43b5587842e1f3c39c85af07a25334ac2d3e50ebd560e285850f0a06370aac0c11d0a1155fe2ee85db021204340858dc31b6e1b2c284557b8efa173a281c5dd0bb6140a982c6bf260955de0e585d08a07047428155759b8636dc953c42f254d55ce18c8234aae3176c2ef95698cce11f25e1cbc70b5e2f0aa01c74f031e0eca002c61b11be238c0838885000a10e29fad3f528053f7e7978fdf09263f729d4c1e727512ab62c18aacaaaf20344529575027154ce02a82429e0318ec6e74eed853a3c02770cee106060c1476e4ee19dc20c6477654d78cd2535aa86c39b25e153d61cd833305d1535e1cd8296a90f1d0c2cf54118b12350a75cc6690d1139de33384809beb160c59b4df18ce6120a044c08903c937be1cd82ee9b77023432c8dba9baf014c2254dcf8666096a6e2c7450f0d36ee24c84709b6b0ccc1764dad901e04e26d3c4ab086d31de38d948687df00e40198ed88297011c0a583ed804202fa16cd36d08750a1e0209498810f37f404382871b9e390a143cdc51b75021e6d88dfd010e0a1ca7a855307fe)))) (q (q (ReplayFast.packedGroup 6 0x5f062178017085200a40a1854aaed35da44b057bf89f21762b76c63d2dd95ef62dd85e2a70759440ee8396a37f171c3c24fa1842a4e0a481cfa1237e240c25684a923814e0e05585bd27055eee02a8244af73160c59e57b787860f145d557b5909a217a89bc1e9083506a609681a895d70dc45754ff79fee44dc1809050a7cb1f3c9f255238236493a6f5cdeb249d2a3622794349517049c2834a859516548c1b8835f15092a2e5468a5306ae2a2ab99c7b12e6658d263ac5830af231d2bd9c11d0a915ec692c95c90a955ebe94281e9068d5eb655f835915795eaebb2835912815da6500835713b546b63138684a2c71ee43db811f2dd5451e302860b0d4541f68b182fb20f9417682e9147060646b26bacd750b065da2bd4c67d27615e9e36082ec99ef035426443bd877a328467b83c3174d5e962d88d2caf4703440345509962e0d645974cf199e25422bd0c2170416084455f569583d25a52bcfc0d102b601a2648c5f519215dfe00e8019001e09349088068a2e745cc7fb8305226d5d6e36a970d16a95256b969494973f0ee41e783d1173d5d360f4974c9a2b1b04bbf41a9879e5d6ca0b81a89a0b345426b84dd1a0932462fb86a2973b185cb4243bd973a2e2c1de8c90973b0f3c1dc8b9caf1f1ee43d587b70f465e3abcec66b09015e6e049809104055bde3dc87b7058a0b1cb7b52458f721edcbba971324895e66025853d08815e5e091839d05d15e563368294a85b0b5ca1657938b7a305abc8c09d04055e3e981825caf1b06ac05f578b8aee2d32bc4c57712a92c260f38b08af0f19ac8e257858b0634c2bc1c54b0aa61afc37a5781ae521522bbfd7290a9d5df64f684d313dd5dee1b58bdcae9707cc1da53ed83d25d2a3f5d3ed0fd6530ab47c0d501065a3abbcc5bb0b5e32b2bbbc4d327655dd63368292aee71a0c59e547b8cfe51eabb8c05902c15dbe33f868119655db60978be2aed74b1449857698aee2d5ab97c5c92e5d5d9e052925aaecb25241af89caaec7160c4a457618b06242aa24c22b045208b4a24575f8efe1beabaec047017d5d6e10483cf08155d66114827aaeaf500c2e857558c02181c351575383d215aa93ac5c724e95d461a2834302b60962ba7c18b05295d360fc8104ae9707e4081574989ea15aaba3c1e708355d160f8814ca5af05d41e192d6ae87113c2b357418cc61a1ab9fc229045a0d0ab9ec66d2be55cee92c9236ae7318d432a5441a95a0f2c0ba9440ae6f198c344573586ee5a4ab99c44f2e3558d634e9634ae63005c01280beae5f13e4b24572d885e10ac2b3572b82be0d2491b9729845a10bc3658612a84b0ddca1288e1848e2382b93d71b09ea117422f856b03d20412b92c22b04525a02b91d25b08ca4d7ab90c6bf0df15c7e3c086f6ae3b0e6c174571b89ea159ab8cc6132e2f13d491b53e5842e0f3c9f2571586c61a92b7ec56d2dfa159ab89c09905295c466ad86d51965503e9e9940f27f95c3e0988b70ae1b1b443698b00ae171ce40bb875f1037206c0d146d98db21a92b84c583183d069e05781a6a6af4ed49ab526d8f9e083c2dd926d28e55c1e2e593aaae0b0e6c149570382be0d22948d29127154d9e1ec93668ec716fc9f883dd0ec55c06b4f93daa6cf1b4c9b3549dae0252745c55701825a04bc660549d82622f12a48c3f929394c8699085e2987715e461d4ee19dc25242b7fc8331e2d33c61b8835719e15bf60ac8506adf70544b28538b84160f1c9c553e58b7a4f92b6dc7cf27cb49b4b335009a0125b6a477c8ef27ca510ab7cc3d9174d069e09681a6adef5a9410156f58af235a2b79d69f294202fab78c04108755bbe9128160addb113c35156eb8246080ab74c24707015b9e0c781870a0d5b960af8346adc7010411a56b58f561e8ca99c3e50f153c5e31995329dcf048cb5a4ee19dc23b9c1808f16a4bf497c2f141a7834e075c0d453678b7e4fc49b39406902b1f0440a4d7596c215e46ba56e183920fca539d6e114e6290c1a98a4494e70d7c1b58a72adc32a2c352835114a5299653584d714c95b1eb638c26adbf018c12d56dd95ba303c1ab8bf6adb741c47e2830520895ab604996acadb3025c05d56d7a4b20d22b6acadd0afe30c2b69cd450cfe3522b68c67f1a1d5b3e6ab85771a995b366bf858316c5211642288dcad975ae45b0857f1ae1345668584d31a295b26598857f1a415a1e0c783b4a0ef160c6215069ad0e41dc834848f21055b1e2698c1cad8b019c12c56c3910201dab55c0632d555b0602480bead7f19fc3408c20ad7b1eac3db87a30f6248ac92156bb80a25a12b4fc0d72d3d52467708ef68f931f24107949095472a8c2698a989a4b2cbc2bc8d24ad73160c2be8b50abcb1b4caf256a583e65a9416556b7831e06141f856b5873a0bbab59c5830d495ac6a1a8382ad5f016c02c8348aa2f003ca8b56ad836202da6f1c0471bc520ce419888f24a95aae19c825aad53024c0d880bea997014caaf5491a922532c20556a790fe1f6c22656a5874202749ed56a387420a5ab50c1c7028d5a7e04a82caad3b07242a9569b87c60bba937c4bd244e49bab4cc1c3028d5a5e2e680bcad2b07e407e5693843a4a12b48c6a109cd458627382d722c15a3e27281049bc7070c6f18142ad1b072405e568ba9061422b44c4bd244d5a1eb439067092a418ab43c491094e) (q (ReplayFast.packedGroup 6 0xde4b1445818b022ce2b24c6bd0d7e5922ac2c18f0e9e0ec2205d585081506a61b181a8b0fb1c3c9515877889e61d2c32c42d0c4e619222ac6010c0a1154c3b587b831200aaaf1c0112bc561e6279966928fa15a43d4871703e21a3c309847b0b4d61deb1a84c7099a11d40fc983d0c2561d62b4856703f21ec42665817b02e184ac39c7430b4d4f2e0c793cab0e31d1c3a58612b0df187428b8759062a5fa2c36c0d5099961ae00a8027028961a631b87130c25619e0248097017161963338612b0c7229447158618bfe1a22c29c04730a5617e299831900050b6e35a830305b5617629c930cb0b74db421c5859812e00aac2bc8ab1119615604880971069614e0e193868d731ae416e58518fa6105ac27c65908e5613634985b909ae4b42b6dc7cb0bc5554610b96daa5bb189caa892dcb0975dd4a428834b0930874b4758478dca1bacb1a584588021c443dd58438dfe1ec4197823705a137c60508df0b083005401180baa3df47bc12e4fc39f860c641818feeb07f02b40578a58b07b1c5c2b654478746511a7e1cfc3060a410ac19d833059960ee36282eab0733eec1829028a01b40345138a3d0daa271a806c6d1144a1b4c4da46d9a0264014247900c8da31b4436c46c38d8e1b0c3dd58379a9232a43698d46b06b035c911583381ae0a5ac18c6bd0d761eeac17c20707be02a40d2582d8e8a0ed2c15c21307aa1fa2c14c13f02824caa993c0cd264d1c36386870b0c25609e3cb875cb04b1a4c26d86aaa737084c9cd53738426031c3e6869309b64dca204c71b0811608e387844f254607e4266539ba73603b2c10c7d52d25607e323864d251160763e88784b037113ca375819843259c43c181ccb02f008c2415815845e0ada03bc70f0ad901d603b800100e9604e89985212225190632087baaff3531c015932b00b60b42bf5c22905a55f8697882d2af73084cc0256198aa658642a542c18d2a1aac42382c0af131afc28053ada21644942978fe099eb33d41e683bb191933d667a8c9a81df4eb40775749b016443c89985331fc9532626d94c8ae770f443e1958528e55cbe3328686adaf17343c653bbae7648f2204c15f286a48dc32296d6827b1f349dd8408826f187c28e810d2465000e09e8003026d5c6e31085ff0cca4ac432a52d18f96082c968570783be12dab7dc2c52fe5596e3e587c11a6556d6018965aa47f1874ada4da78c2e369a30ac615247d4e5610b9394a69f07149a756e58cee5f82b62c7132e9159b61af96faacd31c4cb8d55d1806a59a2aabc7472e5d516e3a19706a6f31c6cb7246458c8a5b12904c66b2cd9481e1f2945aa3cf136c9bc51c1821a555a865d7b91aad3e767ce8f3f9e7e1274252848b1f3528bebfc90cb145e3432865c36f06e62c926a9d5d11aa528be1b68b3e92bf432c517895ea197160cbc4501f893612248844fb3a40e407c904829d1ee93d1e7a390cb1f660a7483d4fb1afd6149c2948fe89f4720e443a4ee9a3ce3ba27aac66b08f93cfe79f848d093e470279fcfa3090e3ec2774cee91e7e0a7c7aa4ee985563ba241dc83b04e1001630d8004afe7016cbf9581183e2168aa9dc09f0b3a0642810c61f008254ea7abd02105360a9c7ab400b833604ec00580b0b01f186c01f8533267a1b8ac06c4a30952442a002c0050dc15b1eb6397cd89ba5f32c05d80b1fd214b47ee580b8a6214bc88950cb9e8e432ac04c0d301f9601e31f8256a6ff4dfcbe94b57b00e2d442b88b56b00f15fcb7a4c3b98762b7c2bb8ada9877160c61d57d1afa25f4a92fc57918713d763e5925e9e8f3d1c14f8f5c9e8f3d1c152902297df2b54602835717dd406ec03905720363bd2c03d8072036098477d58079e3a098c850501b84ce099480d501fa40e0a7c9044ee9854a0ab480f4ed39da60a941558ee8af9b135c60a537fa6fe5f32c02d7d1273932466489736afa34dfcbe85537811e54da810d02105423d02c01cf391f76066c81c58018c525cda3f1c0550fc55ffe6a284d71a6d5ff660c857915a95fee4ad857914552636499857913195fe656a8c1f06e2301277cc2671df15fde086851d26315fd630e9134afe718fc12c57f1a26a14cc7f357ef806a4afa943d2870c3a187c88957ed8d6a1b825cec49d17395fae889852b1fb94d3e0238539269d0fb600983ecafd31acc37057e7912611c277ecf0f1dd60a7c77e4eeda24e0a7c8554ed39da60a7c7684edb9db63bb477a56c3858a5e52929c03324a608d28f1c8eb006a5b0a8e8d1e323a214448e451e38a1e149c8f157e5807e14cc95f56858c365a12849c05300a2424a545c6cb15155f8e30c8234afc3185c95557dfa06a5f3e1558f6ea3cb4794be757dd8916127488457dba14e0a7c81750a9a0620a7c85451e5a3ca42bc14d903aafb319b435157d7a14a0a9488257d58542479c85757cfa14a441414f902caf8716c46a157adaf5a5f0ab64d6c90b065f3aa32c68128c95eb61b897acaed3005401180beaecb5d94bb4500fa01e146c801562782ee16c4b1357d38f9a103abd5c35906e22c3abb2d7ab06e25d92be8c7cd0d555f3e2be8b28af9b1f343534d6b9ad615e45a957cb8f9a1a9c9bf939caf17160c2be978aae9f4c7cba792fcaf9307a40fc80feaf8f5f1c24d848923215f1e8d28487232d5f16093854e90371cec0ba881b0ec15f0e5c983571595) (ReplayFast.packedGroup 6 0x106c0bc8b011f562d4c0538b550dee5d6c1f881d7226609a481e41dd83ba4b0c0538ac516020f640ee817916a61bdcbad910683bb05cc576827f163e05e45a983e316aa1bdcb8681dc84d3029c0a38fe916020a7411783011eee2b6487283ed06ee49742eb82ed2796181c8e241dd96aa2d4433f868b226905e6a528ad902e609f410e83fd160205e45aa822f04d2034cb40841d25860b3c58983e300360774174902884d3529456c8b0102f22d5411780a7158a0f640b9827d043a2bb413f8b1f07c64bd498f92fb030e0de41768b130c0208e412b901882f32d44a528ad9160208bc0538ac507ba05cc13e821d07fa19fcc10834b06f22c4c13488f910860adc052817915da034cb40925b00b60b3a0bcc23902f109a6589834b15b219fc3df8b01045e029c56283dd03ae05cc13e821d07fa530c3b09443163e1e5439b8b4f0bb6063c1da82d50d3e2bb411c832b10b620fc9bd8b3682f31a5433f88f711e223e441c92971086235c1349327056e58c40358b43014a13449564173843a05cc20e817916a61bdc0bc8b552e1a2c04135821d014e2b145a893670cfe134489a90b10cd2518a135c17916aa05cc10e9425083a2d4c37b970d15b22124580417982e61f4cb9a8ad902f22c04961822f07c609ac34d901d2c5a5c8a135d735043a4a1456c8b01045e1074053814701a60ff4168922306760cccb91964f2c5a511c2fb86070f761be46e596211c2905e60b9821d083a2d4c5a881730fa65cd456c8aed0d2a1f140538ac516020f64117817903b31a0459b417985622114353417396a205e45aa8b13014e2b140ec94a516022b641ec834f045e07740b9879b04d62bb496183e3163e05d41c9886910d620e44218271055e01acbb3426b84720af441b826a83bb1f4c10e8b0105ae077458f417382f22d540538ac502e605d40f08b1e82e705e45aa81d9294a2b64589821d16020d3c0538ac507b20ff41418aed01a64b0c1f18b1f072621a442e832d065605cc11b96a485071a5411c97b50579076610e817916aa1f4c5a9928506962c4c1418b1f16020b5c0538ac502ea0f1c1c9886910ba59440ec886b108621b440c88e90f8a1c0c3928b37015e1a0415a8319033d0a0e0bc8b5503c31f4c10e81dd87c6106a0ebc0a70b7e2b120bccb0116262d440eb8ad90cfe029c56283df0f7e08741a7822f0562210441e884310ba4a5c43288f919762c7c0bc87d50b7e1d843ca926715da106c0538ac507be1efc33f85bf28862d3c2ed821d028e2b64117875307fa0774b5b869f073660e20eec0a7158a0f7c2df940682f305e45a941d7814e2b141ef8753294a2d4c0eb814716021bdcb8683c5220e3fa48588b1f06020e6c87241d796a62c040bcc7530da61bdc81e4173829e0554ac68202814f4b145aa885916a6086ca518ad90faa4a141a5841d1626482c58f9337076e2c0416b81e115da1cec11783fd072a09f414182851f562d0c42683972876077c0ee81d702e605e45a785db0d3e29345a882d712a21efc33f8693236a609496a88d511b62344053885710ba22741fb831d065258bc38287070dae1f8a34fc0d32d02488c101869f2dbd21369628b5510b22d4c10d94a315b21f54942834b083a2c4c9058b1f266e0edc58082d703c22bb41ca827d1f562d0c117886b1086235c5a887bf0cfe1a4cc1282b72c62293405284d1258d0e569628b5510b22d4c10d94a315b21f5420e8b1324162c7c99b83b716020b5c39d822f072a21ac42182b10d062cda0f0c73b047209fc0f083950f3621ac42682bc8583033426b82c0a88b0f6ca0c53fb89c64fea8dac4e1166d216638f92c516aa2c0437b970d07b6216458983c5163e0f845a8867f0d1646d242cc859258a2d5458083db2e1a1c7c37b87bd043610541f08b1f16a21cec33f875d11f2235ca228ad9284a2bb434a86a6a88b0da487b4859a58a2d54580970d0e3e1bdc1bb8ad9109308bc81e43c5878a21621ccc7d530fd07861e4873b04fe21240ef81e10732527c19752998f964a62425c29101325e42424c3c904fe1cec15d884b109221744339445065d5ed6bda832aa7ab08e4062869511ea4f54076575184c2098c7824ef99df24232997c7ab0f6e1e8cb2992808ffb0d9c036820d025a1ff499753d7840e4f5ab88c5ff0c0e0bbcba846d1b06e1b44b8858a7a2263ddc24f912893d727b44f5802a929b25344a5802ab14b6294b8a8b3eb14b0d941b88afc8d73044c35c57f38f625fcc1a358a38cce120ac50c6490c9e184ab77d6ef0405627e1158fb2b13b3f0c8aa8301200d35fe310989b0d09160634086831ae515d634086831afd15cec4e85731a9e15d459f45738ae61602c4ecb371a8215ec6a3589b8bfe17dc32a57e789625f9ac4cc6030bf61952c4bc6050bfa1952c4ac60b0bfa1a12c49c6090bf61a12bf5c22b2fd5624691b91bab11f50d43229378add710040ab96eb311b1c441a2588ba44a62260228148b10f2ebc2df8d488fc7088c3f157e7890e5f9cb3254db8c3a536cbf45565808e5592c13c4dd2db54e0e3e1867f304e04f2473c6b309e121661a982d70e061cec3de86d310b2239c392485990b221949c15885a40e060c97981cf008e46aa3ffc0c50ffd620e38785668ddf1bbc3738612b0f7100c34f87ba831b0634c3d585980866162a10d4210ebd620610e8414b0ff))) (q (ReplayFast.packedGroup 6 0x180c176825b13ee4f6c14b81eb1f661e0c20d491f8c1a00a42fd80250c12509417689f7052e1a247d949158326009400b80b70fa600943048915082d246e9649630922b0f8c3c18911852e3eca0edc1db1251243633f94c283b7244448a87cb0b52076c486820b318a247c26b85e311764a3c48d938a9223076c48698c5123e135c217842d279624940bb87cb0b52082c2f188bb251e24442d483d92c4a246e057891a83b728242d489210c1a00a417687d5318a247c21689290d261f2c26b892f240e516c48d891503b62492497c5fb004a182490593370d0e0a5c0e48fb29243086c490841d12592486215842f18ee15dc49140b9a3ce02e4c62891f1252282448587d509ae08444909431258a482c99b8925125e24541db873d0b5e522a490c90b0afe5f044904a09aec224b205cd1e701724b1450458dd8f8e1f2c51c58db8bf6009430483e103864bf614b86871f652826a1885fb0c121a1c97e8a3b141263063408a12a5fb10a421698db31824bf2c6dd4310bf61824343867f141310a4216842f223e44b48988a092221525e30685fb085210bc37a8548a5f7086ca4b51dd84360f9c97d51d5885210b42179749224244cc89785891445261e8ee91c30922475205cd1e7004a005c05c8986b1b31e7c20d58d78af224c2c6ad0e122660c0c81c58d3804a18243d5874531a30a5c9114987b19e261a4e5c42d085e521a4c3c429085a240c4e5896f130e515411789aea5fb4bf4c67c5fb0c121a2297ec9031419272ea1285fb0c121a244e549f78fa60f8cba392fc939718340148429002e10b4481896f01520bb44d78f631e720c040a18f2e8e0310ac21787030e02272c63b89f6b19b15a44fb51e793da2464c6289ef13fa136c214842d09ce1f2c8f386771961632e86889f6b1930f2ca6158c58d426312c63c9df0e724f2c4fc58c5885610b406f84ceb17307c40f481cea1a31c3cb96478fa1a21e3c84150d185360aa48685431830a50c2502c5fb0c1210a421698b91409630e2c18579318628943878a20b18715e4b968a20a443037c91051f9a3f24cdac60c025002e02eac5fc3790e220d140f4841cb17b137433e8f5ca09f46eca174c9587ae0efa5cfc3bf173e32527e4cfc9062a21127e4d04f1f920bfc7de504f85fa0c5c827459b8f76166c3a858bb8eee1dac3dd56b7843a10723a8c6c30a0d0e96b5b83a50ea162e63448902b16f082c2d89320b16b4f1c2ea4f9b8b7e082c9d8403980723d1401d9062807300e40208f9ab16719c41d182989f8716ec2da8c3491f33f0c47c4bed86c60d445f658b18cc619943dd58af8b6e3082c56c5bb183d4f4e9e9841aae57114438d972ab1571afc37d58a9a5d6184c3349222b04b15f4c12589da93a2b240998b06b1232ccc2bc8d28b0ff504c10c8203020602cc908584b8ee21ddc2a958398e2252c2c1bc6630cd24e5ac12cad90b0630cabeac5831751568ea17979d2b4555162fb9544af6b511c20987baaf230a3434d9396984f13646135767824e48daad1d2270599338667095a306ae0d44650575b861a14a4970572389ee5c660ac92c6ae1b1afc28357098132026c33a534781b24d1ab81c6e50dd6184ab52c4df14fd568e583834d165d5686a179226ab1b35dc2bc8b6299f30f7467c555b8f464e5aa8acb790b062ae2a81d70915a95406387871b0705533602e80849b8b1f4c6e2517fa2f214448bf4ce199022c5c1b18ce0a9930a5414886710761531624f803b086d527e9638382a67b4cf437054638e220d22a1dc5d90baa16542a7541b8a8a5a829b3c66926cd4ffe21584512e314f4e0f582d0a6f7035406784809653029c59451c18a2647029b3d5d905260264168534788f220d2997d64f2ff14b8630f955aa5ab44a4293910aa5a7034c16852c78e1e15aa933c20b0b62178a8dac68109ba16f47ae506b8d4a40662c18afa9feb19a4b164fa1a68e000a5a7c3b72faa4bb247fc8ff20760a9c7ba4b1f8e365c0a4a8d0e506023fa247cd89d20d523a622788b189ca61b2445c0511115226ec48930e91170994a8a45998cde1664241486b9be23eac23f4859803211fa40fc09b097e11fa08ac115103d215e257858708f921362ca850690930c0c18a83191fd9211642283010626452a422cffd05f63fd2421c24705a103be10983d3015203ba0d2c17507960692420c29101b2612a41bd2e10de91f8e0e78c5503950efe1df8b9f2f6e2e523cdc3ff07fa54023b0c59529a91c962ee93fe85e31b1417846d78a16051cba446a78c4e1a220edc46b0e7a05f49e982691162076c44d84b68baf16f459f4593880a1a9497394cc87ef154cb2b854e872b1acc08695028657062427d85a0863b1504167c62b08810af62498434856f428c869838b21cd0ad610c81ce856333c45b042858a4a148c7f44283ab465682138c0c7299109ae2d6846b04d3178ca0d859283bb12444454173845e3baa053cb3702e629345a880a7158a16f49c983d91601075e3a292d282f3137c7d0417382f205cc13e821d014e0ff40ee80d32d02488c0a38b010f464a140eb8ad9070608bc1998fbb20524cbc0ecc3052079075e0ee821d02e609f406992230f46106c0eb83e3163e4a140bc8b5316a21f143489681046e2c04a12827316264834a6284d110be235c0ec86aa83af08740ee817304fa034c91187a3250a) (q (ReplayFast.packedGroup 6 0xb6624782d92b95264e0e3814292cf15144b349898c3e5b8a4c2c7110685260625894c51127224c6dd497d88325d924bbc7d5257525ce64a8b9e92df00a400b814292d7050c2a74969a476167a4b3c029002e554a4b2c0b70529105e3ea841692930c0c95f492fa49210e248cd68300e521263d4879f0e691c0631997ba8dfb1ea43c341a58b5a503a0b9c1730052007c0128017017206944f540b9885610b405c41a58dfa27e40d28a030e0207c44e585c713e610ac217857131991bf6bbe89ef034a280c05b899d004a18242d6846b27fa503c44c889713be22bc45c85c312d60a54a0645c3a4fa1e449334173834a280c2e189cb13f205cc05280b713fa267448c8029003e009400b96330b5a27aa2e1c173014a27f448c80b7133a16a4b19417393fa246405b899d02e616a4b198919034a280c21786fd13f2483c2e146fd923221242c380b7133a27f448c85a9257a22e494b92cd04fa069450189ed0ba21bf4a0689de9093069450185cd0b8727b4055896a82e727f40d28a03085210bc4e5817313f219dc2e185ab2ec627cc2a486ed14011c06216842f30e509ce0e3854e834b069434189ec834b06944fe41e38792078a0d2c1a50b52170c42480b7133a1a543e0827307f6252410896db1172231c3808a010af2632a0d2c1a512d61d4ca1889f90b5e624c8984849885610b426884d719ee27ba2e1c0b7133a1a5448c85c1842a138c7ae4273885a10bc39d98c6834b069413989fc834b082c3e089ed0b8602dc4ce842d085e27bcbbe85e3117222ec44b928f119e4ff466189f92796277c0d28499319109ce4f680b7133a10ac21691cd123202e62728cf6816f02dc05c892f109208744b494250b824e5c4b280d3080609cc20a83a112cd09ce4b480d30b8209cc16849678052087400f92850f421e944b3820292d3170400f80d305a2180c12d96b731311706217842d12ca4f2c10e80d3080618342fd8429002e1edcba092292e6217542a58903140a1bec4b789af0b82284a4b3d72d02c1259610e80250c120fc414b955b083524be05c80b701a600943048017085a10bc42492c331a60f8c14b98cf125e169cb548fb2925f4b0c1f180250c120a5c9cb87b701a64f6c3e99693043a100c01486030322080cb55827384e65cc492d4849817225acc6289ef041627b4bbe85bd13fa1a4c3408f5c817302dc05c892f140627f433f98c513de17ec3048687085a10bc4b293cb1091259650189fd0f7e1a4c4ef83c913da1354b1892cb11a627e446794310b522432497c5fb0c121a24c6280b7017227bc4f689fd0d0210b4a2d884993f227b4235911e8c2319fc0edc22f207505ce214842d120627b205cc21901a6183401485fb004a1824214842f258a02e4a1894a102e60bb4308891129460a5c37a93970f46076c99b4173817250c4962860d0bf610a421794252d6e1bd40b981dbb1b6154480691d482e7034c01294a10432007c3048603083610543d18dcf272e244414b40b98172509410c80d3003e00943048603294205cc9cb829707c224446e7841482e708643d887a30f6e1eacb499337067206d492140b981a6183401480250c12180c17694a112220a5c9cb87a32d264cdcafb81c924b502de8f380b9016e05cc49781db10922704c6289b109b617ec30492c5138e1a1c33f84e7224d2126306832100520bb4424491187c247e2424c5fb002e631401286091092481c14b84e70d1202ec488484983b616a4c6285fb0c121a1c0128429002e10b427380bb1f3a2834a228a12908b2124422492f83b625dcc62897309b6259c306832100520bb400f8603125e096c4b2834f12d24234877902b08ca5d424b4c965002e259c014860312624c2c0a1806d25023b82497c9310b06194c4bc4173816e479c0b980b8924b07acc6849158d263d72488c429085a3e747a38a91141905ce2fd80250c1205cc48a89311222260449249298676096a492c60d0bf62504a12837912c624f449a89610dea0f6c369822f20c124462fd86090d0e009430492ef03920f844884915aed605ce0ed8173122a24bc985892912d20de44924969802e00a48ee89670286259403683671dc63bbc18983191e321e0478f4929a58a25e248ac173085610bc4928c77258a2452492d2c512d105ce0ed860d0bf625f40b9871f0dea24a43698925284a25a41ed91070bf60094304898183920f8497e492586d61c7c985892513020e0c036822f1ddd2496215842f18ee26140368924930b1b4c30680291dee0f6c1178f2512ca071c1f082ef1dc124a6215842f13ba31dc494417392fa076c497930b02e627744cc8a3d045e01b41b383791ddd24bea12896913b6246e10d94a282e725f40ed85a9318a4c2c0b9806d262226244b2898107320f6c1f08993130a136c3df8693123624320b9c5fb004a18240b98965132a26041cc81c907c21a1c497899292fb17ec0ed80250c1210ac2178967138e26ac63b942513764c2c4be806d0af61a941cc81c907c21a1c4e0892f852e19fc76d49298af628ca48ac57b12e902de8f380b9122a02da492c57b131d24862bd86a4923f160c2bc8a1d21a2285205bc1db0152064c0128017016e63142fd86090d0e247c7ba867f3181247e0548a1b28a628ea48ad1e70172064c0128017016e245448f892106f26262490c7d30c1a00a400f80250c12) (ReplayFast.packedGroup 6 0x454237c1a3081715c44de41a38c1a17ec3048603032f28842bf8954822b09ac2d4842d085e102c08a8a2904164f2c2e389e314661ceca5687c107965104432812b11e24c5c367875e822b102c0bd81150ab60094304842f032e155c7a483d3053602dc14a8f5e832f0094304842b1e860a6c1e989651eb104560d18115054e065a222d1bd0aae46da0cbc42b085a10bc836855720e504560cc842b022a155c0cb8545054e3f120cbc429085e153c0c9896e822b142c215842f0ab2151408a82a720dd04560cc8197041615741ef8429085e04541539064822b023420f842f0076124c21a887f11062224466847308de179c2f785f1088a12cc36d87d91d8e04522acc199085e0a9c7e341a38416142c2d4842b085e12d404688990076124c21a887f1106222445088cd08e6613c23785e70bde197432f81a3233a12c49d886db235e283c3768a128347082c28585a90aae15642788e93021a04440d18ffb10261514463919f0f821b6a44cc429085610bc8ca8557231d102e44c826b0b5225f42058871942a0f4c3f4c42b085a1fa44918cf709a2270a3f4d3c51459102e0bd826b113225f449683d30af216a420580c30f9e082c0bb85a9085610b43f4932109a213244a747e98b0e064c09595fb262d156e215842f1f22155c7ca440b8f9e0fd410581770fd210ac217887910e20794205855b233924b63e7820b0b52287405c98c5125a269c50780ab09be320a4bec5a9016e26742bc8029003e009400b8937129e02e4485894d12fa25724cec0b71346285405c8923140e28b44bec0ab2c6525ae214842b08ce194c98548998b0e064c13585a90662175225ac42b085a10bc8cd855723450cc60bb820b06621834014801f0bf600943048603002e25544a6846b09a6226449b80b70f9e178c13488b90f2e225c45684b50aae163a44cc46b07f64ff434b80cd11322014457855b0b1d0cc60c980290852005c217857914621bb44b5426b82f616a4215842d085e31dcb96856921a21bfc3d087a90f62053c0f881e903f2169c26785c30f7a0cb4430826b146e28744be8979141e11ac269833092fb4344215842f0ad207e4216972d0f62133c50e81f10f52169c51b89610dfe053c3de832d10c2230445ec57f0422630c2e68a0f147a134ca54426b82f610ac2178c772e5a15a40f481f9085a1ec426781f10f52169c3068029003e009400b85830afa25644a7895304d624c40e5894d0a8a0bb445e893c84d716a40c9826a917b11ac8af9145062a411a3dec42b085e434463b89410b06276a2e1c34b12f90cc6460886f0b8509ae2c1842b085e15a40fc842d2e5a1ec426781f10f52169c0a786ff21a231dc2aa8029003e009400b8959128225844a78931129a134c10581770f8e11ac2f1826b117a22e43cb885d112e594419893fd096a0d74b7f417b8b5210a4215842d085e0edc4ce817b18ee5cb42b490d10f5207c43cc85a70f7a1e042a789bc8f7b18342fd8429085e1bd42a789d1144a254c5118a27201a59b439c87bd0ebe233c42d417b933a05ec4ded8c312a526d638887349327098c781417b8052005c4c9817a841310b421793250412278c9e58a28841308240bb81a282f705ec30685fb262e1e044d8c7310de926562bc895892cf18342fd86090c0625545148a330e725cea0bdc17b0c1a17ec3048603132a26c44aa860d00520bbc1cd842b137a1e044b389b5138e272c14e8f87061a3cca4e5d0b7061a3f4a4dac5fb0c1210bc2ab89b513963d2481282a50d1a41fa4e5c42f061a3cd414e8fd4937b183401482ef073610bc4de89cb0aae3edc840829d219d272e2158fa920e20a7486349bd885626f44e3830f1f0e0a7485b49c7885640c24dec5fb0c1210bc2ab89b5061e3d2481282a51b4641fa4dac42f20aa3e2414e90ba936305ec215842f137a26d44d7854513820c3c4d849c1885610bc8b2855722b126f64ca860d0bf618243018954936b10ac21789ab135e0c344d8d13b0aae44fa4d7c42b085e412c2ab9044932b18342fd8799262e1b3c3c086f50af226524d5c42b085e3fcc2ab8ff0932b05ec1db85a90c1a00a4216842f132a0bb41779839279628cc51487392e7605cc1f08975025a08143e0970a932b05ec2148995208644e48aa830d12ce3fba4cac17b076e26544ba81c70b92281c51482110b9a28cc4d58f791e620c3479d49ab893e12ac8ed49958052005c0c9812d02863fac1b38653131d05ee0bd8799838e25ba205c8ad0aae15743cc42bd84ce4b820bdc17b133a26520bdc99d076e16a430680290bf610b421786cf0f02259c37a89c713560bb417793cb073626f439c817b06960de449e81730f86083c205417ba1a226ec215817b0aae26bc82982bd1f8926be86889bb0aae10ac4d78f87057a3cca4d7c42b053a0aac34590c482f710bc21693cb137a0edc214817b22f2400415ec169127905ee4e387390b5210b421789c125ca26bc47d90551e9241cc7e3886f02d200ec15e8591110e05ec6d649af8bf6182421789af1ebe1a1c14f8fb4935f17ec304842f053a0aac34390cc935718342fd8429085a10bc37a90d1137626bc2ab91511f0226ac8ad49af885210ac2169157229a3df44d5c493135d267628580290852005c217899d2aa64c4a4cec50b0c1a17ecae9499983ee1eea16cc0410c3e0b624cad3171369))))) (q (q (q (ReplayFast.packedGroup 6 0x47d488343cb879632922c9c22d04561d3c1da458f8b4e16843a185d88ab73db488484ab223d15663e692ce896b188434244b3842a138c628446f8b6a241a222d7511df110be7698eda885b1eac3c4442b87c258a2214c0351231107e89881dd2239102e3d4878887bb3e3c2478f92863f58ec8d39199091e46c20d2c4d3034909ae27186aa844f04b47dd41a9825a589a0d3c5cd0aa1068e3e99692832f0f640d3417ba14640ac14f90f4816f0d9c1b986a48073428c815829d1ec900a60698842803f227443784d508d65c1c9d34017805210a400b842f003e05ec4de854b0256050c217801f085200e40bd89bd0a96434405b949682f7089c01c40b780724344215842f18ee007c30680290852005c0a482ed0a92481c36780b70696477497340b7885610bc01c8569003e5cb43d8842d03f2133c0d487a90b3e053c37f90d118ee05ec4b089db146e1a944f4821102fa0b5c196886110b6549442a89a7063e0ee405b417b885610bc01c8569003e5cb43d8842d03f2133c0d487a90b3e053c37f8c770b061f1c4a08959127a25141fc873d05ae594442d885d10aa232418f8697077209aa0b9d1e92006144c8e340b98a1a400201cc01f085210bc23785490d9e02e42bc817b2f821bb4a188963127a26542d787c1007205ccac383610ca624d201cc7390d9e101410d80b7073224dc1db83e10ebe00e44a240b9803e10bc214846f0a921b3c30685fb0c12180c4aa858314625f043769431146626ec51485af0f821ce44b380b702e6268c10d8399076e0f843af89e3007323c413f945e804b4a6446d401f8346065c01c8029003e009400b857902f6257420580b903520f744a6440b92ba02942d4896b121658cc27398c5126d0f760d18197081600e42fd80250c12005c34080bf0d12156c2e4846b132905ee2bb817a8353247c4a741a3ae5a1e8401c81a3039210ac217856903d206a463b90d1083605cc26885c30b52241a0d4c4290856119c8688039004a005c05d80833131068eb988038832f00e40128017017e00e40df81c50392065c0b9846f262e0f743ea87310831065e01c81a9038a065c0d185a90b924c5c4dd86cf12cd065e0cb81a992ea182430185fb0c1a25541078039014a16a43e781a913750f7630685fb038a17342f343d7a2fe149c287918882f715e44b040c98a4e443201cc17b0072633c06443318f9a1ab2135c0b7126d0826105811482f712d401c40c9885210ac217817b0192082424c826b1f3d05ee215842f02f6156c2498fb50aae3e9a135c5571f310826214842b085a10bc22240c989561244064417b885210ac21791c90aae46e2064c42b085a10bc7d285571f5900e60bd90d1007200a400f8025002e03244a6411589ae2452064c583141d00e6215817b2e5a1ec4216842f0ad207e426781f10f52169c3de83f9029e434408a85a9083e10a4c6e822704120cc41028583146e287451c84dd24ce11ac45c8039115a0322113d0d104d503260bb822724fa163c3cb811329ce201445380c901960032198c227083e10a4216896112b2253c3e3820b02ee134c2359267007222e445687e50b1e032406581130fbe539a135c57f0afa2582104c42b2e5a1ec4216842f0ad207e426781f10f52169c3de83f9029e1bfc86885a9041224c44a9896112b2253c3e385cd09a611ac4b18739297a21844658697126e02dc1ac98428413160c215972d0f6210b4217856903f2133c0f887a90b4e434463b8a2512f228dc50e82110b9a22f4269846b147a22e4462889710f6330c4d38593016d05ee0d1817b041228cc1db860d0bf618242148603085a2554108879913764c5c367826b12ea1724503868d14521a0c79f91da84d708443e085a9085a10bc096970b14524f2c4f18a0702ea1cec40a881b094a5082104c429085e1e043cc854e82f705ec13589750b521c7c1ee8173041228cc2e38a29066221c2104c60d0bf6182430183d7137625540969473282e08221eec71f04d625d430680290bf618243018017080a1f5405b8955134612cc51987c10ab2079c20c837d06f226ec0a1898f265227541ee812d04723f322acc26b12ea1c7c20284b3146602dc4d1811505aa16a40128609052a0f7c1d68ee90fd6278a259c5a90b8e28a4198899c84d704542d481970b9228cc5038a2902f626ec135889887331f5420d426b885a0f443f48a1509a611acaa882f520b505ee30685fb0c12180c2ac41158c1a17ec304860302f609ac08a84b312ea0e642acc55914610e662f88a07032e28cc2d4860d0bf618242148603085e26ec491854f037625541cc83d10fd249b42698a1487331834014801f0852180c21680b702e6268c1cc87d508322754176825d06fa263c11c909d213e124c7a74923937617242d486cf12ce22660b9865f8faa4cda2f8c1970c1a17ec51086fb146610a42178a2d3126281c33e91d0832f18342fd86090c0617340cb44b3896612d6014801f004a005c2bc894c896715c42bc89530aee15e44b085f102f6045425a98d7127a183401484b305da0e640b983d112c512ce4d784b3062a15144e0465d80da4f522f8c11531ae1734205455d8d2a3d722adc42b085a10bc8ec855723a5045608a85770ab912d625a855b092622622f3c6f5262d157608a826b0c1a17ec30486030ab3160c4aa44b393560c4c4d7411584d6) (ReplayFast.packedGroup 6 0x28c634a97ca945b02a4a284a2b895a4442514c4df144f16ec4e14a2586323faa511c94d0f42276a510cb1f0701287e86e9129060640d250ecf391ec60c0c7bb4a1ba1ee40ac18190d2943308a4398827a942f08540754a158f961ab2509ceeb287e3c0a507c12d1e5d2836279856894133fa47eb83031f75281e947982e940b189cbaf4a038c461bea27dc4fb027e152a500d78b240635aa030c06500c127fe3268647072527f63e593a093f702ac93f49f98b76609a4fac0a9278127ce4cc81cc93df0284339829493db060c1f282b493d75464241866f0f1527a634986813009279e61d86ed185a15fc56d49e5a0c20c1482049e381ba00aa4f0c3d31385277e05a967093bb51d407e48ef876a080c16193548f871f0c34183d511dd276e279944d0b8e5d12134c177041609a24ecc4e3042a4d924ebc6230a7e1afc39886f893ab14fca7948af8ace50d438982ec8f3b1ce422684490c5e12c43ce88af274d274e314927080030004004813893a30104133925113112736aac844a93975f5455f49c981265e324e3d1c52795007e2d98693003d270610591b4937f14e497f49bd8b7662f2419c04b023a14f40a4470190661c024ddc6bf0a764be2320c0312a4118f631e8640802f005cc5449b1802e61fa4d7c0172e0526b600b98a08ddf005c37749ab802e61624d4c017302d269e00b987088ab005c22a49a5802e61e24d1c01730d1063600b818c933f005cbfc499d802e60a24cdc017199d266600b94128e1b005c3864995802e4f424c7c017308d260e00b92189303005cb99497f802e5dfa4bec0172c6925e600b964492eb005ca604973802e52ba4b8c01724c925be00b92ea849f005c127496b802e328a479c01711e5219e00b92b490b7005c92041d5802e075242ac01725111a3e00b92108c27005c3474079802e01e2015c01700550e4e00b86128637218442d881910aa219c0cf831b053a0e4a435d22710d63d54c1a4967845e2596af586a492c7005c040932f0205258600b92310ce21bba0ecc1d92051257e21094c500764df24aec35512b924fe4af893f06ce26a24afc35b069e24e24aec93f0af2274a4adc1f513312566116822928c524ae2fc892a900b0f2440242d98a2a0b62198c6950661255630b898092a710144b9494f876e3f224a6c743237d2476b7b891c928f598442147e9830e1fa24a2d63f1bf9250e3e7965a92830254a23493d8d324d1a01bc0170572063c995400b806e002a49bc7132e4d24b610593209257180468a4927880a5eb248ec66d24891d8e3e0876287730ee4bdb47c986ae1f2248bc445202e40ac1328eea922b183c2fe89b092273bb481a490f82fa5072486c5ad1eb9242606a8834919726fc26e89ac917b3d4c14d8f3889671f2c25948478d2a1f2c966884704d5227610b8211128d207690985e287eb08b411483f48e1307a420c458b86fa105a25cc21b10390fd61bc89848723098c783418f917a08a41159681031d0c9e1168229163e183c2fe860b0c0a26144af42a38f961a4c9b89414831f063c45e88cb09cd063e45e818f2e4a247415184d9124d063e49688bd031e08b4114822b2e4a531c165890f0d221eac49381f303d60ed419394a31212160c4954327922608ac48b8217077642ac81a829f3009063e49688bd045a08a411594c705961ec43d581f328920ed40c7898312fe0c9c4bd418f917a063ca6387b1289208ac11482cb03d60e444e494a3127e160c4ec4391917a063c1c889470b06194c4ff4391845a531c3d5822b04520b2c0f983b503d6528c1c896b312710e461168391064e279a1c8c22d0b06250c193c2d721b9063e45e88cb045208ac3e7818f07ea12e4a308391298e0b2c3d886910186512419389cc8973063c116822b096f43741c590aa87eb0e2420282a3122a031c10a82290456531c16587b10d221eac0f981f92892275c1fa835712b50fd63e783f52cce554443c85a9113a12e425b844308d215b42d28a2b146a1c240aa858a831f22f40c7822d045208aca6382cb0f565d2c4f242a3919628620c7c7cf119608b415189c328c20e444f0818f142e16c42d78971240e287a1c8c87711ae4dda151c8cb076e24344f0822b07224f8415182a920450e46115838f85420a9c811432787f208b4114822b0f9a084c86e90ab212a0e3c1c88325064e4b7a49ad82d07d124c63e1982a925b22f44659725125a247449384d9143124b645e822b0452097c00a934d0181248e4a3857913e9247e063939a923b22f446584e309ae247248ac9fb07762792486c22d04560eb41d781f30f565faa485cf511e7a098c76b48cb81be1a84bf548c9b12a627a45ec8bd0c1617f4344989e917b267c4d286810c1617f43448843045a5da40e18fe72076438c180899a9133182c2fe8689045661047d948718f9e031c9e0486f8cee3eca421c22b23ca17f43058688903746cc82f83032291205626e87bf8b7a270a3aec7bf0cfe1d72402c7bf1219164e1d681e731b20eba0c7c18f0b251fae1f094028fd30b8c1da47e5802e4ea405a94128fbf34fc26b945c8f7b18ec13b93068f33005cc0f473d87620eb4346c6712be51a1610b84d70d261562306cb070cfe2c2a304c513206d17c601f85f08c07138c53d45fb850a3f922f8d58b0871179e2f3901f223a121c88745e7a2364494247910a8b87)) (q (ReplayFast.packedGroup 6 0xd2c156836706c20da43d987a50e6a2d64af04c199c22155caeb4b5983ee39743d281ef038e106459846fb855a1bec6c782652bae07dc72e8fa10a0638441b4836706961e942ee87b30e6a549a37dc30f04ce3692156c2ad1f4207dc72e8c191c2a0c2c70381c70df6575c2818e1113ce0d2c3d285dd0f661cd42ab8723186e363c0b78b5898330ab47d089e703ee397437d834b0f4a1ecc18783072b9e3a6c0e387351832142c2a18ea90c3e010421c88870fea558c6d28c37808a578260cc5dd1401279e7be8f811cf50ab637d862303ee397429b834b03fa17743d98dd9068a0ab4095830d1f223844aeb878102d23e7a156c34b0f6607f46ec834503ee39744f38dcb0a8a56ac08d95bb1c0e53bc70982ad1b55279e2ee85df06961ecc0fe8dd9068e4c3c1a286c103ee397429b85db060e3e744f38a030a8a37b46f28557187a309461b8adb04221ce4bbb8c1893cf07dc72e85370bba1e0474a8e990aae279a7cec34b0f6607f46ec83450c4607dc72e8f9d0f023e442a2865328ad3e7631186532c2d376637d862303ee397429b834b0bba177c1798f910f0224bc98787bd1f4a37b46e58de51b160bd42ab816f1f3a37627d2c6fb05e624bc3de81f71cba0d2c7c887810c4614dc2ee830d05ee3844aeb8e011d2e3e7e2ab8f9dac2e194c56d492f9b9a0c346fc46fb869607dc72e81fd0f6608dc1a38f9f1f223e8429b87811f3a0c3417a8ded1bb2188c36086fb05da142c2a0801b1bc23e2430f80411bca24bc78b4f9d86961ecc0fe8237068e3e7c7c881f71cba3e843c085371c22372c289816905ee380436082ed0036188c7c496171c161c7c7ce4fa19f4238541888dca9f430c341878df69f3f0d2c3d981fd046e0d1c17987a50e6a0d2c3d981fd046e0d1c1a587a503de56427cecf1730ae3ee2179c34b03ee397490095ab2bde38041798e069f33327c2d78ca49f2b0c1499c4f938066099ca6d4f919f223e4c6ee83071bbd3e4e18683131cfd3e467028dcb0612381a7c7ce112ad6372a7c4c5dd0bbe3de27c3c03f2b5e21f27c0c30f1c013df617c82f51c293de631c84569ebf155c78b952b29cd3c6630f830d1e313d6630f82f51e313d4e9538eae9ea301140a14f359e6a3a6c17d8e7a9e9f593c0154f498b5e2dd27a1c03f1f413cf66e682631b153cee01f813b25b610d26c8cd911b423c5e2ab92549c4b38946d082631e2d259e2ee896718753cd618183151cd13cce2ed85dd1b764a9c7638dec9e63187418197ec9df31acc35a8ef91c21196e32c865b1c1a56b46fd4f258bba176c73892a71d6d3b162ee85db1cf24a9c7624f19ade24f644c44ef9ab32380277bcccf1c793b4e4c4861f27b25bc274bc16702d2366a72ace711ce612c4737426b8d26135c3e5938f251609aa728c61b26825bc26e4c735140136de73a85571cdd34566e483031b6d333e9538e58994f3b2c1818e74984362946868b2506d6325a5cbca9d0b5e2a5a3d6cd090b5e343a1c6cc210b5e306a0fbc1f7032634542ed8ccf0b62570a0fbcd150bb63bdc1c681f71ca216a468a8b970f5a1e942ee85e123fa1bb44598785076e0f9433b855f2b8e329c72a84611c1e3b0c1818e729ca334542ee8bc9a54a2ce42bf8d40972f34542ed92c51ded0e3668a8ac10af22f220fbcd150b5207bc0fb838d039a333c5cb857915812e5e2d481f703de0e340e685db1a2a16c46ea8e97172d35566aa8bb90b5e2eca1c6c5db1a2a16a41c68e511da63bdeac785791dd32d042d78b3a9aab16c42df8d549db75de46594ed38f5a1e942ee85db0f0a5e2437685dd23f9394676985db0bbe4a747284ed39cb234542ee85db2b893a5e0968b3a9d2732ac6c3c5770d492e5e68a85db2b650e362ed85df253a34542d487ad0f4a177433b868b071a1e241db8b9707ce329c6dd92a71b0e334c7498ec71d2e3af418c8e0c9d8f3b2c18c8e109d2f162428c8d429d27176c6f38ded282237826ddcdbb1bee372c1818dd8994f177c6578ca71a76325c3498e35842e60126ddd6211cf60c0470a4d878b520e342a64d3b995e135c6534b978abe0e342d485dd0bb60fb4284854d1a2a176c5cb85b92f852e5e5d985ab175d157e30385f90d110e3634585db0b5217740f781f70c4e1dfc34481cf0bfe181c33483ed28ea142495985a903de07dc0e783ed0bb6177c94e8d15071a157c6f28e951d5e0674a98455f8b5207bc0fb81cf172e12c42af4b979a2a176c2ef8d3b0b622eb22afc5a903de07dc0e78ccf1a2a16a42ee85db0aae3afc230961925490e363d681f7076616a40f781cf1a2a177c6c38de71d2e38d475b8eab033a2f245cb8bad176a157c1c687cb09ae1a4c90d4d159b7634547284dbb891e36ec7244e558aa657342a44dbb88c2122472a4d15aae234526d6c5df02ce0a0a6b5c6290d1135960078e889a2b176c2ef929d1a2a359425084ad08c237026b2cd151b8e128c2308ec09a9704ac2a64d159a2a3a942568dbc9a2b129c2548dc6999f352c5e44cc38b76241a384c7d50e126232651c57909ae56f264ac0112581320e0218b8c98a33144576858318e131462be857f15e530cec128c330afe2b7a5cfc645286928f651e8b490aee2d1251ec5791ac928ee1888165072928e6086851d09dd28de30f80410a364cf251ac53d266522be45781590ad128ce31187312c2d) (q (ReplayFast.packedGroup 6 0x566471641358bba176c6cb92a71b41013e0fb95a71cb9003661b82ad1aba00340278f33026a38547058d8f1b9614440b3845d08b6383c2a7959e826b013c0068d5d186e0ab42ee85df04d204d4987845d08b60a04989854f1402194cacf961302ce3cf209ac2ad1bca0c64759404f801a07bc0fb8e5d038e2d640278f891c15013e00681ef03ee39740e38b5905e63e24737924d2bc236fc00882ab053a3ac4a6b8e32801b357461b82ad03de07f417981f71cba18b40068e751e6636840e396a116b2150c92695e10066142c7518dc30022526443f8d811062389415c829d2c2a38da006cd5d0c5a003461b82430aae0ab40f781f71cba3c5c02781c71b76113409a826900a611242588461050109a61568da50632362a027c00d1e2e30dc6ae862d048607bc0fe82f303ee397402796a116b2150c7368d811c3d013e0068f17186e357431682430aae0ab40fe8dbb089a1184140813509621124027805304d104d60fe85db0bbe04d418c8dcd1bce21646c04135855a176c2ef813510b23af2226c2ad1d520c646f042819bbe37a2121c557055a1774218850f0486153c5008653045e30b2121cf1703de07f417981f71cba04ac0e38b59026a090c6cb82699b023642121c5570a1e0104a4c887f11421acc27780090892044427588831156233444387f51e2e187c0f783b703fa0bcc121816b0502360413a8d8504d21c7c4b34269889a18c431781f704d10a0622686310c5e07dc6c1858304d31b6c39c87c1118e1e74a1442438aae1774563806f1f72136439098b6826b0ab40fe82f31cf63604713400d8c5a35740f781f71cba1f6c43f800d2d4237642858286801b223445587e111221fd440785570c5a08842118d5d055a07dc2ee85df1b76090c6fb8da5021a144c0b38031026a014c00684ef09da2d140378fb908da1adc26c87c704d1090e44687e10aae07bc0fe87b704020c6430e86b30a22362c277810904863734199827505d2582493c424380a622443f3888f0442108c31982631042090c32b82b905025c146e84dd991221f9c447822108460ab40f781fd05e607dc72e81c72d422d642a18ea91b3a39b430e86b300a6360470f863304c62084121865705720a04b828e308c5b30dc15681ef03ee397470a8ef91c22155c2888dd91c1218b444687e109de04346e58ddb8a865a82316cd5d1b1e014c61b8e110aae0bcc70081ef03fa1edc1008f17089a37e4316833304ea360412b801b2e3a488a6eccd5d1b1e30dc708855705e638041568e151df207bc0fe81f71cba574443f87db11423c5c51c8df91b9636040e38b589b6f57b478b4d6980663764a4c4d5d9ad2357415681fd1b6e36ec7998df71b96144422f8d151bca373402a863308c6378402096a7293136de61b82ad03de0bcc0fb8e5d038e0114b5081432bc2142c2a181091cf6380473a8e6d0d6618746ed4d69986e07bc17981f71cba35a40e380452bc2117c6db4d699aba0ab4799855708be37926aecc37055a04ac763845f08c6153c6ae85571d660c647054d5d855a30dc76385130bba177c6ae84651bbe135c6b44ddf855a377a6ffc5dd1875377e76183191c1d37664408ca6855b07bc0fb8e5d03fa1e0451982f31c7907be0f781fd05e607dc72e85dd0bb6177c3988623055a380451994570efa15047098e0923fa12442558e0d253a36aa156c1ef0c4607f439882f303ee39746ec812b0a8a515c15694ed055239e26ecce45062637520f7c1ef1cc9345602d8d8083df07bc7224ca780660144131807283df329c18a8d151c12146c18b8dcb05e638040fe8ddf10fe1f6c6ec8df904ea18ec1998d81260e003c0f74ddf8c360bcc70081f71cba57446c780452bc207146d5803b0871376618a8ca71bbe07bc22f8dd89bbf003c7c48dd99e2e382a6c0c2751e0107be18a8d8f194e345470483171b960bcc70081fd03ee39743d281ef2ba221fc44387db0fea57840e28d811bf209d419995b89b0336ac6c78035040207bc78b8dd91c16117470780ff2ba9043e6c086b303ee575c60c80531f7213bc224806f0e42043c08880c709b2085499f85e29bb3014478b806f1c1603a422e8e0e9a2b0c5418b89e71b95329e61b8e111d960c5474c4c3783ee397427485370a063cca527c731070d07f60fe8e40925f008414b42f383fa0bcc17f82fd05f63854702873103ee39742ee8dcb0a8a2802179c2f3060237fa37dca4f0aee294a179c2d5055a37540fb8e5d2b561bec70a81c70a06384428882f31b565a842a18e090c3600ec5ac8f89125e382a5acc00f284d279e0fb95111cb90bce0fb8e5d0a06384428881f71cba071c1798e130a0638442ed85df2d42493c2a1801b1c123e24705961d0fc2220cb25929d1c191bee0fb8e5d038e56ac28182d50606329cb50850b0a863aa430f80410df63454927801b1f123acc497d85b2c391bee0fb8e5d2b56071c2ed85d50f060aac76642f383ee39742ed95de855b0ab479a8e06855b377c0fe8e7f03ee39742ee85450e6228020fec1f71cba1bec29b82ad069607f42ee87b30bbe279c5ac8c19125e0c1c17995ab1d320d1c2ab930f1d2924be0fb8e5d0df614dc4f382ad16b2306418685dd0bbe24bc9878ded0aae37925acc26504c238446c7855708be382a4f3c2ad06c20d9c1a587a50bba07bc9428b2a8df73e844f386fb008a) (ReplayFast.packedGroup 6 0x3cea044c2ab054a04d40448243021e117c0fe81391bf656b479289551c15022611181390c3600fc299843911062334443880f10fe041c02e81fd001a1ad4317810b2c4622dc19282df0dc208141fc823b032a32ec4af808910d9090e09c861b007e14cc21c887f1142003435997f708d628e209ac2a50272186c01f85330872220c4668887101e21fc08386cf021e117c0fe800d048613bc4aa81350f7a0c84af38f252b5a07be0f78e36890b04e40fe849f093a55c4ae08dc680bb017424281390af621f202ec48500ba15ee0fe8139090e12742ed85df1c2655a4706405d80ba15ec43f87db090a07dc72e8e150a6e3844087845f1c16177461d8f1704ee37e22bdc05d110e203c2428139007e00340fb8e5d1c2a14dc3988e112ade381209ace212b5a385a02ec48500ba13bc09c861b10fe10840878ef90af6384c32d858d04ee37e411181348b1b003409c84851df25f9438f8dfe8af712143ed81fd021e176c2ef95691c1a12c4aee8df904ee305202ec05d021d13be09c861b0d9e220c4668887101e00341218eaf2b3239bc276c6b50c5e160cbf24485801a04e44c4882d110a187c01f81fd2572531481084851b8e121cae08eba890b177c2ed81f71cba55a4006813903fa4b84810850b0a66121cabd8ebc848704e4299803f025610c400681f71cba176c27492392fd2153c2e941fd821e119412181fd0aae3afc12181fd027200340fb8e5d0a6e140cacc8ec31ce637a435a862f08d715ecbf24243821e117c7568465021d07f612181fd021e1edc10084651d6a11acad69223089911ae09c824303fa3ad471195712b8249547608dc10fb621fc6d3444d80b609dc9d74243801a17742ef8cb683fb07f400685dd195507f600685dd0bb611ac66341398272118c087405d80ba3e2209cc10f08be119474e8ea1027212c474f95ad2ae257047188ea5054a36f209cc00d0bba177c57f8579196d04d63198824821f04e4087844d1b39043e09c81fd069607dc72e87a50bba1ecc218810f1b4a1cd43918a010486140c09a410f821e010409c81fd001a07dc72e85371b42143ca4c8887101e55bc6c585450fcd11360fb8e5d2aee04e40fe834b0f4a17743d98da50e6a13bc5004243827236946d084ed0d66090a09cc7b303fa0d2c3d2844d0e6a043c133800d03ee39742ee85df090a142c0b791fd25c21634754854302722d1426984611d8516360fe810f04ce003428592e103ee397430e94bb0d6e002402992330b1a116c2a18de488db1acc51b444d83ee397429b81fd021e099c019800d08da1214285854125c21132242c48503f911360068ea3089a37843f8880b2add11b60fe816f03ee11b472e444d9116558c2c6410f83fa07dc72e8d8f02de043c6e5844d08db1514236444d821e372c6c781fd069600340fb8e5d0f4a17743d987351c2a28049018ef90e46150cbf78e08821f363c0fb8e5d0256043c22685372b32208470a444d9b1e07f40b7810f260a3824018812b001a38447c7810d2fee113440385e91832587a087cd8f006207f40b7834b001a07dc72e85dd0e723844289956f100e20243ed88a10fde22a4445810f183238542a08b4c83fb07f46ca42439b1e36740208242826b363c28586cf09de36740208d8b0a9e13a409a86b50c5e160c12144ef9b1e187428581f71cba150c29a8d8b1b4200f4359810d0c6213bc2ab845b1b3d18c6285800d03ee39742ed88a71142203c46f92392b4a5fa209cc00d03ee397429a85411d9638546fb810d0aae00cc0b381392b9e20243f78ca6850305dcc5b41fd8c6207f414048219c02372c704879d82ce18ba390c5f90ca91b6e0fb8e5d1c22140c6e541fd8e3e1cc432686db0e421e740fe47e19d32566473441fd806607f23cec1f71cba4c143ce8ea91bee143c2818eca8f3b4c140fb8e5d0a4e14446f085031d451c8636d846108b61e7476187211b5a37da3cec1f71cba1f843ce86b30e421f9c29a8ebf1b5a37b23f3c00d0bba32f42bc846c8fc3142c2bf846c8f3b1874019800d03ee39742ee85df0dbe237c47187db101a1fcc390879d0fc237a46f685351982328c23647e1801a07dc2ef816700022bfc583958900dd1e76006879d02ce0e523cec00d0bba37946f480530aae112426b8cc88e4307dc9b08e5c8db700340fb8e5d1c2a3be436d8dcb0a06384428897ef13ce382236dcef9001a177c0b397e515fe2c1c70484d708c2383a0fec5dd0bb639940fe86b50d663bda318c6311b36381474b8033001a1b6c74087210fe2202c39c8e8b021a144c09c473983ee39743d285dd0f6614dc29a8dc88e4300cc0fb8e5d194e3874029806f01c611843128e8701d236e48f68aa10a6a155c74546db801a07dc72e861f2fee3a2c29b95991d2218bc73346318c62377235bc03304c652e2318c1f71cba38143d285dd0f6618c450087352b5639fc0fb8e5d055255ec746463183ee39742818e8b1c0a366c019800d0bba142c2a285431d223a0435995eb257d18be30d8f948c5b186c98c44ed9b4a368428d8d9c890b05bc236c00d0bba2c042b88b02889b099400685db0bbe05bc44594b70fda1fc43fa87db1016221c78b956f0872379430b845d1be637a4ab484871bcd0bce3fa8640855b181c2424281801a17744b242698c021be2121c00d1b3a4afc6d241fd801a392495f8e6483df)))) (q (q (ReplayFast.packedGroup 6 0x96c4cc8da58d1e07ba440c1f303d6073a43ec1bf036607ba127c0d3080602d40c1920708d6093c4548613139517c613a931c85e714a40b395b50be2221c00482f280eb059c43e888100e9180e3018cc09b4714cc18c92e09b3f5f1c6cf4da18236279a6cfd1a9091e46826cec70d0409366e3e887349b2f1dc42bd4d95899e139a6c8c0490175363e02496789b1708740814d858ba602ea60ac11b00551d6e3aa875b220d076660a81d89b0718ac29d98aa949b29346c18a43026628fa6c1c12f02622962526ca4d14f604b452e4d5d90aa1e126aac30d062240f2678c04f0ddd333e1869034997714ec2b44cb785c60a3c0154cb1a07a481489a4ca3afbe449a0c6c18d0b45324e3b68484990740d47b782a721fd30de0f681ff020530664d3859e900f0434ab785572c3e201a4e5c11f02c1249e49389ca856333c4a8482b0982b0c644a84b8da15244625a6d039215a0a7c8984b458c3a00f4ab94ac7a91e43d2550c6130ad128e63349704821f1bbc0874a379ede40d414e90aa93cf11c4176426f86aa08e413749e5934e16920c8c743032126c60ca854c933f0c4c18a8fe892e340ac1848fba8317062c0c3802a92d70d5c1b88ce889db13b4a3a49679ed2442c246910892c332c44afd7dd223e121c88848ef92e603fa46fc21908d5211642289e51f8109be1378fa324d1231e144818b27de488a45bc39b24b122a6031805f03dd229e0f9929b23f61a6426646cb824e1b2c6da488da956055c284488b8c3e586a433c61b2695216629988b725b65962425c54529dd20962b581590291208602282009017202c41090110a5a4002410c5150a2e401a405d00f202920263a283e30f111f9e04e81ee8fc3120423f866f0b451eee07d844a8f6f07bc4cc82008f671ecc0b781671f7d1ece77781691db9001e00388ee80c3001c03047a5800e2e323a8c007190518f6003863c8e73001c4b046e1800e60ea36dc0073161166e003859a8d8b001c3a846c3800e62ea35cc0072f691a7e00389b08cb7001cb774631800e212a178c00705e117be003869e8bd7001cc3d45df800e622a2eec0072dd5176e003963c8ba7001cbcd458d800e1b0a2bdc007306114de00391ee8a07001cb8d44ef800e6112276c0072c811216003965288e3001c362446b800e51c2225c00712e1111e00394828867001c4b54325800e324a16fc00725ed090e00392428477001c9814223800e4ac2102c00710cd080e00392308403001c91441fd800e48920fbc0070f7507be0038202832b001c361968a827315c45954135826a15fc2bc8c2c826b2b642b88ada821f1c3439a405d800e06ac914404f800e19b44b0400da8fe3552003c10f027207f4003845f00ba003470589551c1a56b41528dfa801b0174709805d0bbe043c027800708be04e40fe849f0076176cab4800d1c161b6c70684350aae0234258887f0fb6222422385eb08e1022639192be80bb017400382a71c890176003829d055638ac73081f71cba18843348da2800f013c09c800700ba560c6d4405d809e37540fb8e5d0bb6142cafc400d809e04e428786da800f36cc003810f08be3932003c05d02720104a4c887f020e1f6c0fb8e5d2b82022428180071d6e003478b8e20801b07dc72e85032b823adc0878043001a1edc114805b0f7a113419086b91ce2046c7a7400780ba04e4020949910fe22243ed81f71cba02240e2810f008607f424384b12bba54dc00394931c2d001e0fe8139090e0174020949910fe22243ed84b1000e041c044810f0f6e08042269223021e1ef4190805b0452010c00680950056042408d82dd1c7902260278dd480bb013c09c805d0c2e186c6e581f71cba07140fb8e5d1c2656fc70a405d821e117cae08043009e07f409c800d0f6e01743de844d064215ec7058e0d1b961b6c21984b110fe041c44486b92a6e38046fd811b012a267a02ec10f08be37e470595c103fa04e42bd8e0d08664924aee404f809e56b4ab895c100ba38e46d78dc680bb013cae095712b5a37ec70982a51b55013e09c804f021e117c0fe805d1d7a3acc243813480bb022408681390a3a00fc0fe800d03ee397402e849d090e3aecadf857b0326583ca4c405d8272022428e810f08be00fc006843510fe221c3ed88a1101e0174755956f1e2e58747428e211a2a39c202ec00d027200fc044851d086a221c407810f08be017412f956f026a3a0c39889671c1504d609c80890a3a00fc21a887f114222243ed81fd0aae12c40038a388113013c73281f71cba14dc72c40078bde17b4003404f83fa04e4121804f090e121409a8f24809f013c09c861b007e14cc21c887f11121f6c2ef810f08be017412f81fd001a176c04481351d8a39bcab486211e4a0654aee81ef1c3608ac334863b07261ac4bf2871f263902262ee85db199d013e09c861b007e14cc21c887f1112043c22f85dd0bb60224121804f026a0654ae09574832b07f426885dd0bb63c94a9b8e5509623d4a09ac139001a13b2027c0890272186c01f85330872220c4668887101e21fc083800d03ee013c35a862f021622dc16f86e1040a507a027c2430272186c01f85330872220c466887f11121f6c087845f03fa00340f795ad1e4a196402786e10bda13bc258800788e2001c225404f8486022409c8533001a07dc72e87570fc2013c0c981c92afe) (q (ReplayFast.packedGroup 6 0x69464c504b86d63482823c36506c62d4a822d0f5093a43a21e2c3c5167d410e6ce89af29bd40fe2489180a04f048c0f74fad9f5a2b62812cb2506aa2c3a130ce1904c237f27dcc36d06aa2c4a708cfb9166533e67088ae087970f2c64343b9877233e2811cee503ed407e309856a9f4f3e9cc5a8552a02b16dc687501184222c92807c09d05314036786909704c640e2704d1cf1c124c8c4055007a8ee401a804c54b088e5862362c4470d89401ec4385b70b722ee2802c5bb0b6a348a800c5bb0b6a358a7fdc3712e291c9639281f683b304ac0ec4ff3a2c60ba2222c44520550e468168391211d3fc61cf82ea9fdf027c23f4feb915209627eacfcd07e13f4e4b091fc9f9b02cc05a802a91bf0fcc46f83ea9f9305744cd4e0387e6439a6ccc57b29e136363a181f68f171eac3c54935926a0fca132ce191b3209941308d8c9b3338646cc82631c0531de11b82570477386411d4b9f963e191463b49b1880226c45cf8b1e9f8f429487c90ff211e43ec24390fc9f8b0b941bf42a19e960a848134f61854e0a6c7b04e7d9d862e0c1ea8b8e96eb16b42de8b748fcb210c3f281ce9c5f0f1c5c14c8f816602d47e24c8b9cfa38bc14d8e029913323c64494a719152e061dd83d317013e0e7c19051053a42ca0c3c3b3030e279c1d74f97a1823e5c14e905e9f8b1004347802b03de048c1a44fc19baa07ba7dfc5e7310e425c89290ad223a443c24391169f73304c1ad8ce49f6f476c6064fb585da597a7d6cc0906ae2fca7d4cc3d0af22b827d3c5530a9e06d42cb85d49f4b3e945b685b516e13e962dc979286df02dc1b7836106d22cc21b7c36f0d4909ce2ea82730b9d0dbe1b9836f15f53e8e87490ed21e6434c87882d920553e8681a910b1fc243bcbad8f9fa06a425413090ee9f3b40bc889830321ad3e56929902e9f230ffc0f74f8fa1223c227c4d0a321de423487690eb090e43a27c0d39519f53df67b4902f053a429a5e7c5ab179d3d9e0fe84470a9d37d66fa8d469ea717fc22b4f4fa112405a51dc03114753cf630f82632d751f76309868f1dc9121e24386618cc2023c25887dd2bb93cee028826317393cd61f991049e6719c40fb4e5fa1ce40ac15490f49b6336c472f82ab1bf93c965668ad306ca2b7a780cbeb15c20dac6234b4f969e5f5c9764ef9afb6444277bce291cbe0a7c6fe4ee58c6e1c72770c5cd0aa53b7603489989d9b3f6c18c91069d9738a414d8dfc9d8f40ac14d90a29d8b40d414d90aa9d870f341ec83db175522f6a3588bd054e0a8480e4ebbaa0a3aea760d0e71eca0a9c81548ff91fe40b47b382ab22093afe38781609d7b1984bf343c596822c741e28b0e9d7738a4a368db09d6f259c24f84871ed93ad64b9966a9d6700fc7dd4eb18d4a160c57e4eaf920e341a756c6192fe93aae19e838092d754d44b597ab164925ae4b5951c9d5305a40b78ede9c93010c9608e489d4b07e491582d09d473a5c1f44ea1813a5a8a74fc01929422d624d2c553134a175274ed4350aa62802724c8d91c913a6e1cd82eb0c0e58b274cca912d713a5e145839b1d2b1c641a44a4b89ae292a29bc53704f53a2e1fe98210faa1cac7454e91813a0a5a649cc931afd302e569857918153a36bdf85d49d171b6c9fb4e878e9a1d244ff4e8387fa02547414e858c423952741d73d0d71324e64992e29d0312149404e7f80f64efa73dc68f070539e60e18e1a9ceb496c13b92d29bef186c30f96e5210d0ed61da87491bed39ce311857b0de939c62a79313014d23e680488f929963b8229bc63b0a6d39be36d86889393011c4e4413782ca04da736d5f3122539a6162827a9ccf1ec43d187349ccb5d9c91e4e61ac56081272ec749076937266e48630810f580c0434e598efe189c72ac6db0d0d266e059899a9c7b19c471e4e4d8e9e5a1a6f4c1bd1bd1392602196ad0ea1391631395469c83174c05f4dd58032375271ec3a3052538e62c692f89c6f5274c4e8b509c670b8c4b94e31889e139a716c8a904a938ae10c81cc9c4f1ea41cf834899bb1dbc66e4e23aa3607ac7114e2581f603cc0f74e23ae2617fc29b4e218e3207da70fd059207e0c147df4e1d8fa213ba70dc3ed249d385e2bc8b729c2b15e45f24e13ad662b32708c35717f5383e11d825a9c1b0cec0fb4e0ba4ba22ba68ecd1d0b5a341a297c52f101538264058533239d1c96392871707252e162df8b849c0f454c18090049a37181c14b41398272346c702c579165104e62bf81389c032c94686c5831a19291e1088a469bff1b3422384f502c137ee9cb87a32d2537e69de83b51bef1d341c94a9f89ae2a7a6f9c16f02d23b926f6c44725f133763bd81f692d725ac1af8cdc955b058448e47198e321c541c946fb955a1bea551ca91154537a674780bb02c2174a6f3c66f03ed2a8e26f8aa29bcb0124a494de18d4a377e2c18b008e5f1ca439781f69bbb4d9c1664dd98cd20e4a6eac02102c1374609480369b9b0e846e5c09d2bb137261d081ee9b8f5274c4e80a69b871db43bc81f69b8307b40ff810498b331641ab8af282774cd409d4dbfa2d645b4243916e9b7b59d4b384dbb812a1cf41484db9813e39da494c643125136ce11b8e1908e20d0436d83928ba30dc4682458f8b1e17426cfd7c71b3e464a6d7d0bd216a123c85c4dad846e38640f7868f0a6d36ae3e887869b53) (ReplayFast.packedGroup 6 0x25f422683492bc224ac5e44f25810201ec22f943508c6191c32687310e661c4420088c32182088c01080cf0cd63d5434f89ff1ea245ac93a8bc885bf0e1c1bf808b192a3d1416f48a7b112555c7a842df9132117ca1a84630c8e193439887330e2210048608f2508020114c448f510056229c02b96af05be13340dd86992f013c9679291518bde4542860d79d218145ae7d8943b0aa62cdc5d79887195204b47f24d3d845e3eea548ca911532136469e516589be13745354d559aaa3eec1878fe8a2c747841998fe1060243728adc77f2585412618b903c85ff0bfc18a9048a18b2f8426b8be69973134c65c4ccf999e3f82792d0a721724c4c2828a089d47344c8a296109a2732d426b8cc0986f442c81a91291fc20c64c0745eb8bd65aac1214a2f9e62434a4aec36f1e4a3fecbbd8c108117118c04549559c3a0dfa491cadb15a250b4567420996d22f841048be68ccb2c9c2bc8d128117117c3328a2f19ee456c61b808b0c8e248c9af821d0faa362cc10841b019e1cac7d997d9216d248e323864d1246627c67b93ed19463ecc47f8c050cda24744aa86a304323a8c1bf492399ee30dc9698ca31f6623fc6028e3d0446255244ec18f113a257449197fb0d2a4dfa045c62108be1994517915b186e5cdc04598210a061a22045c96727da01dc32397fd0c4230dc86287d122c61c443958bef01162f241158669021d458e1028dc3108543163108cf7312a12d486286691f3e457e6028f889d9b3b34816512187be0f4c65250dba066436c1819120a2b728bc3268665089a4d7c9f68c370f7a1c4422680d30c7608a48688fb311fe5bec10288dea1a343449fb5159823a3d428abc6eb040928be2318a2ea2ab046cbe24a2f8cca117c5178cf712ce4fb48fe9503286a15b4c1e83830f424b8c7cf9693180a2552517c45f12ce113498e935f0c420e1c51789549497292c528514d8faa1c447c94cf19d1a153a332c4630cca3d1464a914d0c8e33c40228f5123c2021402c80571f6623fcb2a81b908d533c64b38cf122a1409683a90b9069e0d9c1b08b0f317e2c92678c8991f6636c4651902519e2429a8a9cfe1063244a28a8cfb11f6623fc651906d2172429c0ec88b70a9d4536332896708be47f4a818eb1286a0e0c3de89551f3e0da4a2c5149b1364fda8a2c36106ce2ca21aec35d15ed44fe3be8e44a27729242718b3ca27317342a4511788021c4436d50fd89c62a542bc8a48a17332bc2718a7695af3ec48534a0983b22822332c9671e8a2264035855f0d16117c31093f712f23ae4332989b098e38743de8ad707fa4b1484f820330a21e0c7a88fa11f62154c8534ad795ae0dfc7c44f6da17227ba246d0fd1eda12347ba4f6d894a122c7b650fd9ede446c24c9126891b123488f50fb8df613846ba50d18bfe60dc9da50cf8fa21e22710c4011c4143361b68355163542d6ad190b4a18f5bf450050bda17a50047ba49f7ab0a27dc48885d4a18b30dc39586470a06081425a50c1918607da85ec4912179413e827946ea17b12647b4484190823eca67cccf91c2142ee7d592f12441424602090909f5b307459e836d1a152c5658a8faca04b41bc294906c980b0a0c682836d2d8d2c5609c813506da0d542b88b1495af409453196dd180a4dcc56b50b9a8de489a85bc1f725a662ca85acdf12b0a5212859c4cd0f621eac366897ca153441c7ed853321f13ee692495b6983327bc7d947218c021c825f8c4f918312b5e56b8bf106ae301a7d6cfad1f72337c1ad8b2897df40945f7495d924625644ae898ca14f2a4c2718d449783604c2938523221d18263048fba8bf72f042bc8ac4850b0a142fd852b22653d7e84a911521ba3d7c89150a59d76370c45e509f8a064fda613c4d7147929965328c2709c6299284ec97d0999425e4b782d0a12300ec79c5075983a138c5315067976a135c5d64e6f8c4e1dc47375063a216437489488591fc13fc642c90289e9717d4c304f4580264c2275bceb71e8a419c24b8f409e8b123c2498f4a9d6f3d1483184a920e90c9675b81ad06493e4e1bc97ae996f07a40e54a3b845632da3ddc0f30f7527d61878f9293d30f4c4fa47c38a3e28ea26ac4d513d116ce2d987c28547135c1514017a112005a5c0c3cd1701388e1618e2290b300fc42c44fb8b9213ea22ac5f508a924ae303892a84c3098471f48c78d923fc206bc0d7118d20263e988088e130de43845089ae4a2262843c5950a6a17dc24180210bf2141a11dc23704751ae61fe86b88bdf199c1fb43958a3e0e52201c4030bdd42061ea9382a0ff0f94c424663ae5650d2281c6630a0541ce26586449d7b301456a836317bd3ade7a881190649259e75b89672236124c7b7408ba0563d9487490eb21de428c876808b1d7941c691e82512e5141be817911105563da2836cfbb1fce0aac7974e8980863a2404240878086021400c80a5010e3922832cd3709b22a4a4aacf6521de43a487590f512aa43b2330d0312066405c81a86612039418684c91191e2e44b282fc54f0aa61724284505ba22640bc18c8fdca04b495c812504d862a0bfc826505986c20d9c5995055894e4492829c3452e7e1a3a297c5190a5e472a828d0511eea4e147b75051a0a2442c2559126a0a3129424f9110993f411487749e58a9a11024dfc5a7137e27924cad73f132906966258c87193e))) (q (ReplayFast.packedGroup 6 0x210a4d2cf4f213124de05f95652d39024e1fe840106fe537a02dc0571c1203c403d866100b6119422f846300863d9c01589ab1f9a0254b4f84c91ece191c326924f0aa6153c0498dd52d6e24dc30385090b8e0fcc34591e4926f0e4c3518d9d1d19024e2a784c90c9a1c7c49b870f286a26944ff925d0ea61f445048c370db6257c69d405b88c6015c23280430452533c02d844d0ea202147b3802b12c6024cb5e8e668cc3015c33080f781ee3a2234fd89b0c42324c3bc86868cc32fe4330872129e2015c744807b08ca626c9fb8bf90ea21984c4b845f08c6010c60288211f621a7c1c18bef1f4232a41ae90448d3f50d434f80bf012e25842b9475183e603c43a84c0597f2198422f87bd286a28025fcc3fd08022fe2330c0571c1203c46028465312e1c84c4d845f08c619843118655212e4274af991c50dea402496187d30ed21212330c05708ca626c9fb8e0901e201ec602989708be118c0218f67005626ac04a89610cc23ac41179502a0130e1c4ae8f8897f30e145fc4c0580ae1194c4b845f08c6010ca67805b263a113404286210c46034ca378f670056258c04980950f465af49428c0489f7266c7e681c909f64022410c0f101ee20828b6c9a70b45375605f8dd51c8145ae0de81b103dd392664a8057289e0ff43ea821b1c92106a8b1ceb912c22f22613cc271ae930164898c0502f543ee87d91fca1fb17d49a1435d8d4a0d743528bd906be2b3286ac2ef2eaa176a0cec19d242941268248fba904307f441081c310863f3201fc03f2691409e08f9026a17b39bc34547a5808606ac0db87a49c133a2402bc46500ad202e0fe81488a5f382440585310a5d42363a28484a0ef15e46364373959e0d34569435d86e60d725f6c36717d9409631386db0eca1a1a7a2c5790ec62ae253eca430af229f2664cb070af23322792cf251e893ee636d916a9f5b379c23e440385da0ba44f397972eaa0e6c201484dacae181c4264f91a74649627a2cafd06da325a6c5d6b114013556bd386c11a2b048c08f8f9105d52fe64ae8e3e97df35548158fd9063243da2cbc5970a11120e6f3848296330d3c58c4b15816e0d445fc4475862611d2515d031206e58748144a0f94122592495c55b23f9239e2af86f8913b22747b48a2b221d227644e84a709523dd244ed13109563dca337d2270ab517be7d9839b11fd11d618090d487ef0fdc2a7860708ea14222add0bd0ab513c61b38361069e2c3222acfa907a2302a21dc77d0d15022e29085291fc9015e2318056810319ac33782233135015e47380570876362c067892b141d015e0408ca3010240d40458667192a442c21d8481095e015c7f08529050e21fc3ed845f222a51bcadb844d212910ee0408ca3010240d421d845527da3dbc885803b011619dc333845f12ba1c7c1a58077113a191c4ff86b109e21bbc360988d162913c6885912925aa0c3c95f443b810243bc729916d0102442c81a861f21de0e1c1bf87110e3e3dbc01d8e5301161ccc3988de725aa10ec43f88830fb6233427890dd1a2a4254326845f222a50d478b9123254e4964b94863524c113c6885861f22524b5418194d888ab022c278834b12ba115482886670c9a2fbc25a445589e20d2c04588e708aa17ba473c081194517be64a8e7689e33d1464a808122163dbc04590ef070e3eb4828980d3146199c8928587206a595c89185ef0a1e62241438fe110fe043415388a109e243fc47386b1140a629a7d6c38706fe1c4438f889901023dbc885803b1ca6022c22f87330e621934323903525aa44546f3912907265994358887f257e1f6c8b18303212a437478b97292245020623180809ea341dc56e408181024144939808a97df1f4444c870d13fe1b9439a48a78efe6142040c8a701022fbc257892b1132117ca37844d10b63d443ea864d250a07ac266897d1cce1b048124f5197de117ca37808b229230625f7c8a701162a447a88d8a914f02044538fad27da12bc22f946f30da1134bf98bef10b53eb6040808b180a489c01c48a78102229c22f946f089a12bc42d8bef1f5a4de487e4f2586ce0d845924ad7a1d214a47ec485ba1d240ac875908d1f72599222ac08b0cce325444c98a30c4212d422a86470e1a216c6cd4455a5c611548fe48a781162b5c4534d8da0563f6418090d295af3254507ce770115229e9138fb285bf1f4c6c6408188c62b5c8bc83fd01160204b3193ed043a362c4ab80cf26f65e74337822281032b5c8bc87d507fa02040458c9505be015c398872b1bce0fdc7d888a7014e180c962905b1e4a127c507517988c60dfc200808122db427c82848a7896a41422f7c08b20a23d1464a88990cce628c8b585ef114e27fa8b5c6ed23592b5e045838707fa2b5cb3193ed043a362c4ab8f51819e0b7a56bc383010243ec22f943480af0114a6680568103022c0408ad7043a362c06783fd1ea145462ca92c6a1835d542bd4f51a7da598c4ab82de9bcf19ac6f34f25978a138c52e4ad79e4a3d44aed873108c62b5a7a8c0811e4a2a4464a808b0e62117c231805722a13c9622f8383286a47f2530c3190c0524ae06a8d8a864b29842718be680af3d141fe80451ea2021410d8057064a13343d1933685bf489c73b8fb281030e1c1bf808b05be598c9f68959010201ec22f943508c6193438884011e4a0354c36946f0d3e) (q (ReplayFast.packedGroup 6 0x3bd42f9982110be1aa43ae88d111a62c8c5af8a55107e0f040be8215302a03949e7485f89a2138c2658a4a8be74ebc00d971084cb05b43ea81551092399c39a84ef0e1e099466483270be6477455d820b15fa1a042de84dd27ba609a2f9ccc91616183411ed821047a29f2193c35b0af231fa132c7d509de0d3c1b38b1704ca477455e83d9304229149c985bd161d09961a787d509de0d9c58b8b1b0cfe608452293fb0b762c3a0b6c15504ca05b436783270be62c1c57d87cd06aa085c57b8221160615c458086ed161618341ea840d2f9621cc3cb959c8be70db41ad8c790af2088464e432782da1cb439382650c9a05541178361069e0d9c5868b2f044204e437690591caa08c633f903a82db05544248e67046205b45838afb06aa085c57b8e1d161618341ea840d13525f2a0b6c36d06b605b46508c790af215fc70e8c9d1936329454693750cfe32647cc81148463399c117815506c20d9c1a78849161a387482c8b2f0cfe1a2c81d4155864e055413287bd046224e458385f30dd61bb48ee8b01157615c4581870f0c8e081432bd84d131e2bfa2f9c7bd04620c9c0aa82650c9a18343ea87271caa43d2118c3270faa055413287bd0af215fc11886e50dd61bb48ee89b3197a051c38782210f66191c4ff820514c21b6c336901b053e3bfa118c57f0af20c9c3ea815504ca1ef43268647046209943938e55136e32f40878445809e05ea193c15504ca1b3c3de832712722c1c57d832f16161b9437586ed160215c4581870f0c8e27fc10286850d322bfa197d26910e6233c1ea90810bc2501a193c15504ca1ef42bc857f064e1b9437586ed1366326c6608cbd0e1e191c4ff82050d0a1a6465a43278af208440aa82650f7a191c4f882318442298422242218c9a0c9c9bc988f247a399491b90712b521a6c743820282ab1ef44248e6704421f5439a84ef0dfe1c3c664823115ee2c0c0aa85f323ba2aecc108a430152195c1978237017a242a32bc4e310c2217c46088d7257a1aa42d48677303917ce585860d3042290c11ed3fb0b762bf2118c7d50e6a1c3c66488490c8e19342bf8579197a26dc087823d199a47741188b88847b15e433f982114fa01b49fd93cd1e3a16a42d78b890cce4eac6634231b04229f403680a9017a3b5a110d02b04620884323864d1cce21243de871f139e1d4c3e88e1d0e6a1bfc38785f3127624e457d8af71606410c93481550ae208f22f9c7d10e6a1c3c37f88491cce38743a982210e3e15fc2bc8cbd136e26e464e8c7f021e49a40a8823d8cae21d442e832f065a098c11e8f1f0dc61ad42f949cf8f7a29e45838afb1616183410b89cf24d126a64d4887694f3191c3de8b19088a3c140368a7d14fe29d45308685151a29e258cc849128e191c3268e670f7a2c642228f0502d615e44f89723126e2984a1a84f5311e48f49ff80d324460a2c1774b198af215fc65e8cc1193623a43428cb494c346ecb6f807693e3332464e8ccd24d219fc4e7c3d510ee4dfc4d4c8d70f2e20842f093e6932b1cb439382050af6280a4b1cad1129f10ac55c4937a46e46ec2b385690c865b7a46cc63b088921160278efc904319fc354475d87b619fc3ae92c90d511ef6117902a8f4b19fc87a475185f240a23a7c74f06a2526a3a7cbf70cfe2fea330c0d32e25177609183b28b2f0c3c816458da04e0bba2acd1f321cd13ee3ea9628890f5afcb374455843a1f5420c4403816e0da458c439d92fa131a0b9c5b90b6e2f3a05cd1e902e6149405c426f8aae1c02130ccc10ab2326a0dac58d13fd04c60998131158103de19a839d03dd021e4a78844810b4a7c6b6407b8ee21d94710405b965615dc598405983e232da02bc1c1036a07ba011c5530b2e153a00ec05708ca117c231804300d6198400e805b00b208ac11480231086236404280870e5a1cc43939285132a396403d8ef90a52024e7e78fbb053e3f9a043c22d1f6228244d940859086070cc35407b831e27c44c5826f139d016e0ff87b91c32391ca8384cd1ca6392c7148ef7090e553c727405980ae03dc00e86610c8e193402b846508be118c021875100b21cb43988727250a382403d8821010a008481385dd292a1ef47d087270e621cb41f6899900b649cc7b68de71bf226bc1f591e480b7132402d408588be015c232807b13561324021802b012a19843968731250a118c27d805700f6010c01580951f9a19843968731250a191c22690d12f2226bc1f991e480b7458c8af405980ae016403d88210ea21194330801d08be118c021808507da390405f89ab012a1324043871f1f62016c3a987d10f3230dc7518d131f12282484f833508061e1a043c44d2456399c4b1408583263f348138447262628248318ca909ba330202dc5d91f7d016602b875108ca198400e846300863254042944f1c92021c3d2805908d63ec467a90ff220e40b45308fda803b015c07b86610c8e193402b846508be118c02d872d0e621b9c376928504c2024c11582290c1600744218899128e20841f587ab0e9e3e84c3689a922bd098628583ff03f6391c6fe826107d601dc97084551c85024e02b846508c6198402d87270dda1cb43268e550c8e1bbc6f38e8900f6208422f86e70ea242740278731250a010c04980bf2f22113427dd15f1f41024e27d91e480b7198402b84630086024c02d8023126e) (ReplayFast.packedGroup 6 0x2b52087cbed02de0d8c6058c0f151a50d42bf8c0708b6117426b8f271e565574779404f8196191c32680e507fa1f54027897b159a2f9c2bc857f02de2f945f1870f021e5c8c39a94b10c0e1b6c1108beb14c22f64176867f1e2a0c8c77d404f8faa0ff406586470c9a039402791dd02aa1c9c37681352daa08840b189330409058e1a8857f17e505564248e670e6a13bc387815515ba2ae40b5823c804b0094354404f8faa0ff4065864d01ca058c36787271caa013c56e8ae102d619fc3ae87630e76258a027c64702de15e41188221009e30e2118c74f1be63bd490082f51e29013e0b7898d026a3ea437783db0cfe013c7918df31dea10bc17a924d1e29058e3ea88491cce1cd4277870f1f52055456e816b1042236c46988c1119e4fc455c842b15a22b542dd880482ab0d442bc8bf48197193407280cb0d9e1c9c3968155159a2f9c2bf8be30dda2fac33f832f17ba0ff472a90571e3a4b840b3917d26ba3fe20aac0cb01ca05540b186ed026a5b54118857f15a605ac2378ad484631bb4604898b0d0a1e64611898f30fa07ec101416382aa032c36780e502c62b74569832f15c1058e0aa80cb0e5a1c9c36786470c9a03942bc816313225b546078c4518721bbcac38c3f134e5134b2681f103f6379c9e341638afe055406586cf01ca058c1328c13186a1a1461589970afe08443268981046109962bf872d0e4e1b3c326832f04ca3024b9794bf0d0e445cafa8e552e463ed4645416398160cbc7d4415581961c9c323864d01ca0ff40aa893315ba058c37691dd040b081456c8ab902d61a442dc92d082c703940aa8add07fa032c39687270c8e193438f8ae11caa0f6c33f90571e3a058c2aa822114c2428465387f111561614a1998211481058e33f86cf15b605ac3ae8f450e7610ac568415587fa032c39687270c8e1934072857f02c61bb48ee898b028e2dc44d782050f6604b436d866d02aa3f420b1c3fd01961cb439386470c9a039472a8163132209b4b6a416387fa032c393864d0e5a39542bf864701ca058c1328997186a09b622286ee84cb0f6c33f91711e3a059c7fc941b231617848c2845d31061afc29f8a0282c70ff4393872d1caa1e947d44155853e3fe2065c0e51092399c06587d50e6a13bc3878155159a2b740b5816315c2477455c823d95aa16f44fe868127b905ae26e8ad482c7208446a88db10ba230449193f1129d055606587d50e6a1c3c0728e1501961f5439a80e50e1e05548ee97fd0af230e45b9868109ba16f43548817032d0556a6f8e671092032c3ea84ef02aa059c0b1864d0e6a0394387898d0e1a1c2c37f8fa90af230e45fa867f047a134427184d714d205ac612423d9042235446d885d11820cb49f882d716e610ac5ff416b927a115410e80e7255a199cab28ff8819703940658add15a649a443b88d7047a2b52065d4df1cce191c32680e5019625ec5f38bdd0af249a43428be510ee2f8438788d730460814268882117d5032ea6f8e671092039406587d11c3a1cd40aa870f02d6302c1e684072ffa21dc46b8579187208f634084dd0d51032e73388490c8e03944a382110af215fc065823d181e311461c8a6104ca5b1c9368c1c84cb12bcc11844f09a21184936885a847b399c42482311812302c60983db0cfe08f460384d7022a476c2df8c0d2c9a2daa11ec70f3046113c268947d1f6d08c64a183cd0d0a08c47d48c2b186a1c3cc3e844f03f251f4b3484cf13fe37c4333817a8197032cb6a8c0f188a30e49ba8c3f0b663072065c943047a302c6098a8d286a301c221845b08ba135c349890522ee3c6c8c389bd018e032cb42423d879a1a141188fa9151a30aa118d26910ee235c43988cf0cfe20849bf85e119ad05b6278816d15f60d5457b416d86da0d6c63c41559dde3c7c18183191e26368477140e792fa139448440e582da1f541fe81550c9a191c132872701ca039c49f8231160e08f437691dd040a2c0432b8aba847b03940aa816d07fa1f54326864704ca1c9c0738231160e3954585860d2036298411e423186b60c9c6408a610afe31f43768e55190a19fc80d40e781ca0994393864d02da1f541fe83f5044233240738b030f9615c458086e70dda3954585860d203608dc118820312fa25bc57f82c115c508c61fa86470c9a1cdc74389a715f22c141e498210b5e4da453e40e784ca05b41fe822101ca15fc07386ed2bfd039e0aa816f04ca05b41fe83f50e4e19343ea8e5501ce62fc36089ff0cda3bf2073c3fd07ea191c32687d5132a211408740e584ca1c9c323864d02da0ff40aa834f06ce039449f8b1701ce1b9437691dd040a25f48a28abd309a2c42073cb17045e1f541fe8e5504622c6a072c15506ce08bc132816d07fa088407286ed23ba45140a398bf0a0a1822072c3f50e4e19343ea83fd1caa0394c5f86c112de25f40738b6315e22d1c066826d14a2085426c8a2d250a086c564426d87fa087422a8ee702fa5dcc80d417d91524eba073c7d50c222bd45a587cb09ae49ec4689297264e08dc7c940e587fa1c9c32683f5045e1b3c3238203132a1cdc74389a701ca2d8c5908b5d07b61f040be85af0ebe23dc47d88f110722304432926305aa2614c10823714a209b410a94a901ce4f3a072c3fd0c9a1f5472a83f50c8e043ca3d80e48be719fc5a040e587fa1f546f3822f2036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322548c5df039526ae4c589ab0991292eb658a4b2d9129fe2938e468107020c00e47d788261f5a3a4c54914a614222c9c59307661d241764a7da55e3c2253cc3bf070129a681e909b04c63c4224bcf7b092e453a236d129221611b48914061836e0182516cc75145a2bca532ce870761298e39892dc94c31d943b88e8094a75ecc2a94a4b842e5f42522d0ff22520c5481a4a43906a26da164cea70dc20b247f94493a32e124c8d24a41ad66029a51fcf6720bd28b62bb858315dd27e6989925d141127c688691130a2e443a4f1cfab1be24882446c601254e22321e5d675079659c24ecc3331d4d0bf617e84752051273e92781199bd6045c08c8e24834b069464b49b9a1821be24dbcaa3152126a64d49389224926a6c068f6909363dba1bdc25d06f609624add5451d2a0e024a9c2cb03e607e46e846458a1a44321e5c13f02823ad204dc09b1ced0efe4a781490d1e046c1a443ab866a0cdc1d5895b03dd0ee61e583bf12a60ee202fc64504aa601c02f84ce8797254c1e583be933b480492e854a931b133c4c5c0d913c510b63d1842c91a3210c0e991ff23ee0504a5582530f6d102e3d0840a8cbb083432e413d8d2a04f2130c8d10ad5084e64d8261042629ea4bdc57f15f9258eb2c861b26750bfe17f905c929f0044a7d493f890a4b8a2d5c5b50b5634221d5c1ef0756163249ec68f069124ee17486e105d6409c26197548b5f33142d78cbe927332fc2d68ca89267125c254919092471a4c6b149198b5616dc668490b8b6a16ac65648d3a7be5f4a363c7a111a50ebe91b8a00875b500c54583af075a1b1cb73490591d22eb247bc5b52029234e3d487b10e49206e54684e68fff234c40d4125824a54ea1fdc3fb0ffd061e0c388f185d65d5437041878766061c0f997550b2d236628184b491ab1ca47dc42ff85fe41f2469d04d210a0bec8b448d18f521ec43da872491573454176463d8c7a0e4a432d0b910c31374b5243a9836e36120c8c25704761d1411b8e1904ae0954716823b0032006c0c84359a5b23ca42568ed885e319c41d4892f05e10d4e1a9835906ca0d34677485fb15e305a1a9c35919be0d4c6904849842a28b21acc6a519360d6463e4845908a0c4417c8fec908b3ff417b914a9073424c48c482190aa1e1a3f3c0990fcd205e72689ef279520165a98b2906ca2c023f8c0131c711ef68748f65095243ca070c01b01c2409a3d9c0bd017600646f447a5ab0a173a1b3c36716da02a45314763a20e44143aa91028baf175c57e475f814242d230ac883119a18523aed5071e6658b23a7c1eb133a073239bc73717d505b60b6874f095212ac8c5474f9f1a129c7c547398e8a0fa2351d2f528063fba201c4030d46129c81f4061827e06ac030802a880745f48c5848f23050d7610a820b147d05560aa840306b91cde1ef8b688e6b16fc7a4470b8f064e9237fcb5b0aee2d92377cdf50afe15f459f46e387b60f3468746dd8dd21bc41c946a3a2f612548ba416da2fa45ec2568f8482ab05541ae40cb82da032a34fc57d0d491a1e70890cd19f1032e06594d28caf3aa497446118c2202bc0568a5c8c232ebc0548a928c1b123c88f432fa5d20cba304d89b2e2517ce11d8fea8baf3ebc58745b39d8e439a2cbd02705d9115611584548b0b459483a457188ba36522accd8717c913c647f85ef07d113668f985590b2e441a22ac739132911160fb84850d4510be350922101be5f82215c7991c390fd681a8f0b04ce43ba1b9c48507250da6312931c86cf02bc0568a5685a71a8406f82d286b74b84775435580123e1a1a7cf0f1dd60aac76a406f806a01ba197cfd921d243dc31790d2864f17cc59e42f38c46195216ac67f16c90b064ff826d8cda19c41014265ada2342a128c64508cd08f60fe91ea84631a048fe42218dc617a436e416ba0e64c3a087c22f05e503962d794a913b222e40ef88ad26d5013e027816b04420394390989b06ba257458386a512ca1c8cc478a8d26f250d491b825120e22bfc22e92e30c46135c8ef810f0c190396027816b044203941188b07040a2bf2118c8d925c50886027816b2d65081634090f482d70394027820502d602dc1b48b60840b013c072816b016e257410291dd03460da456583d914a6175c9c94205809e03940b580b706d22d9433f822f1afe40ea0b5c7bd01c9058e272981a81cb013c7098c3b0e4203944ae8155151a623c9bc943504a24c7422e920d14ca3d449718623021e3c046bf867f23be0c3c83d415582aa2b7c1a98ace82ab0dac58a40e5809e30cc61d80e502aa4a0c31b863b0c724de42b389d524ba36320aac04f18760554546988f26f250d4128845d25c63d440b597cd23090556027872118763d440aa816302d71a04a814163a31a415c18c83031ff201fc8a04155a5c618dc31c93150ace07ec92e869f2285043e91e8e6505de5a6c6e240e58e4235fc9a280e51886311c1ed867f22e2463482b8303063245047fc811b05de0e6c926936281cb160c56e8ae10da619fc8c640cb97da0dca027c0e50196013c0878acd29a615e42bf816f17ca2a34a1a90c508b6117477992e11e4d043e087815515ba2b4c1a683cd28c22b3c43b84010442235c09a86ed15c205ac410415597da0d8c20082211815043e4248e67021e2b74569834d079a085ca308acf10f238744608ae113f2) (ReplayFast.packedGroup 6 0x19443258275070229f458f850889eb22643458d1d04821944325885504ea119c1fe83770fa64b141c5878309ea051c5cb844f17822a7c57b4b9787fa358227ac38b0f0622642a48d6109ea158431e4a7d962a5ca2525ca0919dd22be4838c9a907345544f34809a24239f2120c8090c4e090447386531a39090634588090dd20904200877d0efe189c44c8f4b2e6e3ae47379865067a22f42b880bd07522202120c8391012090434548398d16202437486ed0eca1dc43bf86271a3a22641fe8377083607ac4bc889920461c943338570901334743298b9710721a2c1a58809028e4b144574809972e20e41a58809115f0e045468a4a90132e5c3458d1d107233c43a9825f258a202405e8ecf2e924a1c0538a7d0872220c4668cdf08ba22ba66fca091b092e5e500883990721a2c678838b07021524529868b09ce2a3431085098ef2157cb9b86891d721424333945b19be0fa241cc50b0d1633c43a98d1d04be0ddc9628809017a154c2a48a532bc650dc0a192872bb200b45cb84f31efa10e444188cd1b0a287450998d50952097c7188d5304ea160c41c4d85a5c240a4bf6903c972f259437d8a1d01522e5c2c18579179535fe849955e9ac33d2c2af97370e3a370a525c6771495331e7978f77060a3d8a649c44f073923de80288f71a0d1eb63d685bb1925291e10a8a4695473a3c66344759fb611d481649e79546279a697cfe521c20c14899435b86b63c221d4c0bd008e0ea2677ccef205e3f7491a90d699df4b84677903c9a435d4c20d45a18fc2168268ed4d1213d18f636d863c8a2b14b428a912e9a2b157cae34d13879a6012684c6b312c533e61ec83db16f533c63c1838a99df4b847f88fba99bf393419b9260999b15e46664cd7a21614a47f048afa4b222ba665c577152933263989344998f011c0a44cb78476097265ad03521fe0c4c7f04cada1e617848774c9d8a8e4cca64ac46504f5324e3d685ad1a5d323e76d97790b5a3342645c5bb0b7a2dea644ccf10bb12e5ea408aca85330a6480780991f812ac65588b96990f554464b4c81a2862592590cb210d492ac62dd85ad156131fe1c086631401146e895851b226531e663c8ca90b6e32ca63cc5b50b76331263ac657160131ae7bc846698c71504aa649198fe6002403945af923216ba276c4ed1ac901760fa805c8d47489c3514717a112425a0c0c7170301317e1f08cca85bf0ff416f4c5987c6371261bcebb1b6130ce0f98e22858f19b41634c15845a3052615c22b1bb130960fc8dfe981b08a46d449bf934e26fa4e6c219191d036e06d8e9e849f02cc127400787fe001a211c42313991f9610c87e4981708ac74b4c09845236b2403c513100d2f0e1168db280bb079c02e49eb812e27aa2d5c5ab1a3905ce0b98bc2969328045468a4b94962a9674c8aa494975b2c5258693168615fc2be8b48953f582c2718a9e980f192c1c94b95972a40ba5a1cb430b063582602c30b0d3d2ffe62c8c62871f0e3c87f4bfba1fe320ca348ec49713470c810907885432e241508f96871f0e3c7b74b95a1f20a9c7b44aeb98be2bac6354b81933207421e0c3d917020f045ca4bf98f424cda5fac141027e00aa2eec2ed0bba0baa5f9c1cf02fe0614284446d88da40d25f6c2a71eae0a6c2478f5a97cb19a4ba793e897c307c42b44bdda0720a6c85642f185e207da5eccec521fd2f3681e9107054e3dda579caf321350d76108835c82470bb4175812325e92966c258b14927302f445e490b970238bc64347b7815a29621c5c38b017a2d7a267d5a113dd0b1e1639712896f242c49c438b8d162d7c5e680471d1e157cb3c940d2b8e5b64a2d81c5085a22641c58629131a2c0c4db82ff096e32221c5cb5f179a011cb3c96d90abe1a2c5ee92c5036e011c747814910ca5034ae380bb0122516c0e2842d1aca22645ec87b70a920e049738eb1191636bc6c28563099e139c644913d071645ba5ecd45b1d1e2f625eecb5f179a011c2af868b2cf25b64962940d2b8e450c0db80471d1e052405d809128b6359444c83810f6e2f662849138979f0e1c0274bcd96be1a2c5e692071fea021c747855f113221945e7862913a60124669973728b626342e684b7160632225e7c0870d4a3b846ef97492626172c2834bcd9d1e157c34582ef27f250325c4cf611f2d2dae12393788d3f1a7c6f04b5fa7f222f25aed1f723fe3b740e84037806e2d6e4b79222950b25ac26f8a84802f00dc00b44b7896e43fa5a9c5ad16bd2d2e10a8a74968f11742674b2ba63a245a591c5bd0b5a2f3218bd23d12c90c2e1858316908b21148b9430b86163fa4184910686170c2c1888fda96432e0c1b88aba862f439c87b83171fb12c6681382e888a35bb42b3418188a2159a051c18101452c5e1758b1588020cdc36d4b11a7925d5a586d23f2245017e8dd922100bd2c0e4c5897d10692bfe77381cc95ef3f84894903506323f848948f0b206a425430e81670d6d2bce7e58319202d2bc635986b521bd2b6e4db8e5288b31164a1a451fa2563f9428f9132931b226422c898d09cd109656d842495df11646ca44259e1640d488a912521ba446c7b791230066014c2124adba252449428b912295a709e400e4ad19b865552567cdb50c02373a55eca0910c92ad626e84df156913364c584cc95470ffc17447b78802057c3db40c98a22)) (q (ReplayFast.packedGroup 6 0x215470d84ed0d1602cc0e28bf508164b0c53c485588f25d3458480bf07ee011c70d84ed016659f460a87e99b76479223cc275017e0fdc421804704be038c07980fb139e118402e81ef03fa02cc347861302920e04746850b258652843458de11baa2e321fbce79017f194c05f83f716be0fdc05f88fe87ef02fc421827504be038c32883f724e61a2c2af8eb92586039c23c83810fd24a1c5ec8d051a760f34579905b215255f478347e9908649cc2af80e708b62bdca1a8c2688f302fc1fb868b25864fdc230845d070250d44b28a0114b2021a1fbc0bf04ea038c1fb87e906ee11e407b91e510aa34ec6828af320b60f348828f071e7640b242ac0d5285e3a6223cc45b286a479404a8f6d12ca33dc043833708f11fa61fb974d161202fc13a8381043a106cc24920d0ba61e8423c91e501ee489c6dd8d3b12be49744fc854f2ffd11e6421804908b6525460543f7817e09d412f846101e603ec22e83f7286a25948f2809d010d0fde6ea80e30702106c3d192d323ca3ec46f0835b1ba2021a07bd035224e0aa487f40bf817e0404b4a86530ca211742728461009a03dc1fb821d06ee496c1f186311f664fdc6b0870b0c16239c34f43f7acea0e041fb93f70ef2606475c8b1512690fde1c082e3a86a19bc8fe40f7817e0404230804d09ca1174329969504ea097c3eb868b01ee08741bb925b01fa0b8c31892271bf238f41f08fa71c450b8e3458fb281ef0e0446f83eb286a389c3f489471c6502fe13a825f0ca602fc1bb984901ee4b141f183ed05d20fdc1f682e908c21174171870b14121a7a171c3ed05d228242308dd50d3e1184071850b06b503de05f984908260ddc32586510ca609d412f80f724d6483417188f107c20fb467c42e3a41a1a2c17183e129d6282474e42e3a41a5d34584868b043a0fc4bb48e41076a01241d189ef1bf24f1c2ea8a09130d03de13a80bf06ee104cc24821d01e603dc74d96810b2d03de13a825f08c2282475340bf8c961944329827504be0b8c07b8b09017e086405a80b307ca0724b4783f724b21f844f285510a5e179c6fa43f7941234ec57b40bf81ee5d3458483812ed20fa405f82e507263a4c42a83e907360b94bb483ed1d6a2a34073847907ee280275acdd501c63a7477e8ef91f6255f45794e9d9a76244a749d76907da0124b2e845b09ea2c0c605cc2715ed02fe1f49769163e02fc1da80491d72302c4f78a0912c23a4a07bc38108c203cc07d845d09ca50d407b80b501660f948b597010d1e0cd419e91471b861fa207bc381286a0fa407b87e90e1628023f4c0e31baa259490188f885c7194c1c0827507d65b841f98219016a02ccb478e9d2e9a39fc8eb8e27128e00ac17187e911fa28246478d3b22493a761c0846108ba3a725c6cb8d1df90b8e1f583f305c63f324c3cb851a76261a711c5d91c453a9e3458dd501c611747d8835b86b6424c6bf8f949d471a2433380e69d3f1a34a348daa817f5aa405f4e99812a271205fc0bf012a60b22d7ca090b5d38e62298e389d2f38f448e81f69d1b01940b04e898b025b4a73ec6811a653996245911c9c9714d42204ad18422085c57d4643af1e09743218ad09c930ccc455409d866a02726adcb1f02be027604e81ee8aeb15d46ad867f1aad0c9ea3c832699e713d44e54ba38a9a28025c6cb8d1df125063d58941272d2e666798b9907762e8a679c3c707a633ca71cc6132f4528fe2a9887d0c2628fa3adc7590eb644d2717d1310eae44ca42ac7791e962152714cde726f52d0e37796cb09aa2d0a711c9030ddd388638d8a009c2b3304662867d1951384639094f09c17270c64b47a5a40e1e92704c7a30f561e1a6ffc39b163137e60678295058e17fc303871d216d37de2698d5e9b9723fc6e588bc9bd72c7ca5584569bd3191cbec8222971303f444e809b27e9261e4c38b889bc357cc6dd8607115537566fb92aa80cf08a4033802a99f333e417643a7813e1202134c5f504d1027604e83a71a3616322cbd0270b2d37461d38b189b9f0a6c15490c290133b0c4044dc5a05a43e41c892e0971f5c04a754b85970a16ec5c74b85970a32ca5c6d4cb171901be01a94b500dd2a062d88a808b2f165c67cd75513cd1cde67c87369b671e646d54db185220a4c00c8f529b5f1e843d494090a8a1e1a485c7a90f3e40921e0c3c112152e3e2de8b8e9a7734ec65cc4dd19711d2ea5992f1052e1d2c2cf4dad87fa59d492d8e2c9b531a544e04da191c62034afe4d9daf4a2ea26a9d08320260c048b34b239646354a523c217148d2166888913521c621647f34d95a2224b8481d4d8783f204a44c54d85920647f2128c44d04a133be05e968d266d2fee24d9110972f24747d943fb841a0fea2cec59d08fd19be3378fb28923129c248900a9543008427b901e91cf13d4504894f29c22a8227ad4351c15090668e827904810b363be8cf084c32f9445e42419a3a194c1208d1d113213d43138e450efe1dc423382750c96239c22782cd0df2515c30386bf163e09840f49592859b39143bf862711321ba44bc8c2b059a26dc5fd48e789ea189c5cb88e699bf3b2c7214b979a3a090432584f5113239143749865227e179c8fe4b4985f63f5a53ec62711cd215675c8689162a0ed2284c247285d13d628484f50cee0d2c5a483808a1313d4345838b0f06294c2a487791a3a) (q (ReplayFast.packedGroup 6 0x60dc276864308c20064068870b2aca59ac5ac44ed846e3864c1b810116125d342768642834b1884114863b0726199c47982371c3225e40fb81150f12020c388871b1786069423081011cf2283a0d2c70b0e9239e4b3a85a4822b16a43b585c70b9a1e0c3bb8e33047618845cc841911ce5e8426884e50abe4fdcc1b97371d7219dc640921f228604544e181a499032f0c0914b99846e38646e848e78ed61ddc719823b0f061734041804f046e38649fb86db0c425cdc0418653020260dca3a825d0e362f0c64043bd82ce0e5219dc33b1252239c1c2947524b504561de81151731392e96183869c67388c7198e41810609ea719ce231c4f020c0274419843a1062711c0831c1b3474238d4f706b50eae23883aa8317062c97a4b699c1a5c3c5b44e0d825a5db2703c69309ae38d26fcc6ed0b9a1532473c7a90f4208ec47349e78f420cdc4f349b58faa0de44da4de18d6658023f8ce4b0a6a1fc2363c6c70acd219e2998866826f099c18681369ba309d484f437586420dd26e7c61d00660c3c13382349b5b1dfc7224355893e03a479e406f86aa01ba6d2c1670a523d0a4cfcecd133e41226b0c8a9245d20164028d61208e412a6b0c6a506e2326a1e5c8430795354e360920699f30ebc1c0482190861f44324864f10412d1e2b68a00906b2d1c41a46fd8f421bf23c7c8431b650dce3b987670af60dca18fc78f063d2bfe57f81dd2212129c88e4aff9b2a41a424883011aa645742478e0693e72264009801b1d1e27ca36cc6d91d1e0bba4f8c7452a651b6657f81d2892b58b44f844918db2124480184951ffd292eba48a4a8f1f41a46e7878f05360aa424790c892ff0e044bf8386935b1e143a0873f135927c675081cc921f29ec6278cbf0a3733044878c8c8a2b27c428a851a96bb210c5ae4c3d90863f248ff4c158f621ee42168e6f0f152e7ea2382c703ed081e10380a926dd2e36041966a87570eac4554b5fa4ba52cca1e4993a052264c8454aa1815a47f2477c9b70181235611b8e190452455a464c4ef1d7d08f60e2823c8e2b09d4494413b8d6a042c09d440f86da103a353c65308ad18261bc988e89e3194c0274457803a013a0e8c6670d4d05264218409043a0ff4041841b25865a54b3a80fd24b61e843cf87d503a203444b981472bc20ec40a48377017e5514550829911790526af0838306920964aaa88fe80cb4ee400e8100804f102410e8149003a115c07e969524b6033c0688c1500ca04740138b9f293d019600e821d01fa050c4b983e71191009e61d80270292019438a813480cb052400e821d08ae03f406a811d2cea033c03281010fc2104c0a3846107fa294c46a89032ff9115e73c8149843a115c07f8409043a0ff422b81fd0292182410044579086102410e80cf01a2034c4b98c15023a106c3ea8383173e30ea07fc01d02090196204821d07fa03fcb5081c7003a150c5ac81430402009c06a845701e60194635445788122d7c477840901fe071c0a196a1043a045c1fe820116b2150ca0d924707065c8c00e821d1b5a0354071864708ae13c207fc21d01fe10245af88efa46e0de461d4399838a273a07fc399070501962048b5f043a48dc1c19719258e620c0a1897300ca3f3404180fe80bb03cc02e8e248c13210c3044715803a102410e813f0c12070c4774609803a102410e83fd171a04fc1c189730faa03f4171841a8be711e40fb4409808a011c92d821d07fa5a5420485f30faa106c3958e971f6517ce20480471f6617cc023821d008a03f492d86088be710241fe8045008e496c00894a5017e17ccaa28cf88be708741fe92c307c630f2204c04507fa1024a5280bf22b63912204ce8b08120e0c345814700220114023925b07fa59d410e969512ae012c00992c30fa60f8c3bf876d248e43542f98b1f06921c5473b93810e91102602292c50282102468dc3fd294a1bdc05f4cf9852a3eca204c04702820114962821d07fa1a2c20487d5241630f646f8fb28813496c1c18c3d07c210245004c3da58a1a2c47f4c0b802a009c0a44b8d827e050410e83fd12e603f402e80b31b4924be7d985ef125e0ba25bdc2e905d6008468d4b5f8a725382222cde7088929e67928ebc94b3085c8084a139cda328a3c5c7a30f1527e6c11864d1301279604193b693bb05040e680490a951cd639a85bf0b6230f42798c408e6b2dcc5bd84f30e691b860fb83370dc1261e1c9908d2c59257e2308240928f07cc6c348e78676095a132c2650d0639f246fd69501fa034c3184855a37638b40f8807690735fc4888466f81a227721fbd42f0d4238321adc653017d0b8e0e189ce817f02fc12f80e307ee09d4080846105c6188475c92730d16157c22e866f06ee4b1403f81470a163df4943835b1afe284a337d6952f461a243058f4b0abe1a2c75c9675070250d44df866f2cd6033c5fa8a008cdf051c3a4878311790b8e05f83f702021184b4a967505c608744ab81ef019e034441c92c50cde627c5fa86d1196120e61fb969505c608741bb80bf0202118413a825f01c6051c22e84f18a16375447f906f1f660d6c6bf8413123a20e450942e387ee040423096952cea0e04278821912ae117417144f187ee0404230827509e2139433744f1870213c458f91fc892f125c254848f1efd11e6338829487ef02fc02383f7108609d423c8b092e9a) (ReplayFast.packedGroup 6 0x2fb424983dc8017066c18c880f0fee20bc005800300da2d1215dc78330a1075e5de97fe82fb0154211409383da034407880d501a603cc06780e301261984148847913de21440be82bb04f6239c1ad81d7073628cc9618381147601244b08e011d620f34882908f21fe3c1c79d90f883af07b4049866101a603c406a80cf08f2214415d827b11ce0d6c30389ef052203cc0f9873d26b61e040eb920707022c7cb608fd2857705f406980d501e2024c33080cf08f2214412f80d101e6038c6198275057648f47bc83451e16449c88a90ef21ba186402982f524a50d16049866101a6035407880cf08f2214413a82bb03e60a4439e956508a50aee06980d501e2024c33080cf08f2214413a8c3313de0a4406880f303d60e6c51d8e5f082a01244b082af8ca630820bec0d301aa03c40498661019e11e442889ef052209f406880f303f207ac0f980c3206a40ec819848b0ad208dc6198275055e0e6c0be902c855f40ac052873d311a0d1491e83b70f423de41579285206220f4258929705762baa2b4c0f101a6035433080cf08f215a4428c1ed0bee17fc32a8de9009d15a60f680f11dd6405c02880f3206a034c4f790330916198430381f901c6097c13d8b9d11ce0d6c81794f10a76116c2b491fc82fb07b406981f30126033ca6482910cc203440f5817d186609d41a08a3b1cbe105416380b510121f4461045f38d023f9a049c0d501e6244c8f280f11dfa033cab2828302ce024a163c1ed058e17ca35bc2910eba0b14b2a4687818a285a200c21b06fd04ce5b480a7157204cc56643fd863224621c2c6190d6d07b60f6871f1ca507b60f68dd31bfa30dc71f83851cc654bc71d83010e621a921c2cdfd03da374c18c861d186e38fc20083fd0a561a1c5a2882d1056302c40688cd1cae543c71d810b29b2214438f8d9304f20e12729cc3729f238fa61bc40107fa539406541ed83da30da727d52d29d1391e17c94d88c5b05943164e4393161322074cf7501d2449a720c53b2e4133ee35a92b69267059c78344939266124a4abcf4b0ca9191667d8d490c8a3512478caf904fe2b8a08fc2e92f2e23c408f89569c6704543454e29803a3b7a426c6c12ba514d6843853508820044009884c8233071408c884a923300f45a29233123220b26f0c30d04ce48ca612c5cd0b962a2a288c5112fd1302e41588cd105a00f418c86b3238237825cfc543028d093e10c824e83ff2e7c9ab418b9086062a04cc1ff01312fc60259566822b1df408a439983da0e62207c20f081d2d6e0ff8e28875307b41d449e78c022fc23ddc1ed0f75112e0f6844a91fb11e447e459d8f62279a0ebc3e303ad027e04f859c965710c44b0425b84b6180411485f516b609524add61712b507ee0fd8c2481cb138c07249958c4626524d5c25f165519ae335926e8087010c4d54061808e01821dfcc0b077d266e10c899a9c5f42947d9424f8452093a01bd089006d2e064218b8094cb210c5324bf18bf22fc2164d53d05912c5e3038b16939f07b44e742fd876e0bf222ac62308a901ee313807a8c5b0c443164e198e8a17341f288b29bef082c2de80af2522609a6e8c6ed303937063f382949b13482c05e4cdf85260a5c75287e6977b13746fb44d389ba134c5de4c078ca2301a5a9c35b06fd2b6e0698716950b29fc32986ee94ff347422b49458c52274c4be890890070c1c81047b981da200c50a47af8446013a3d3c25f00391e6e17a90e48f1303a4b5d4763808e02ea3adc7630eb638ba306c4a70c19123e87990ed091e43a23acc9611841191644f8c668a5b3ba42dd8b5287ff148432243b98c2e10a20fac1c50f1907b63cd81f51cc60ee40f68a7e877337f40fa8e63014a07b46c48e3b0a5a07140f68e4700820ffc1fe86871c8654a441588cd1e621d4c1dc452d814a07b46c48e4703ea1a1c6fe80411cc638ec72d852d060654a4769882b091e23347278f3130a61d64721468784be00744a241ed950a1a1c0ff81ed08c203fa343ca8503ea1ebc3d3840107fa398c3dc81c50386396c72187890eb21a1cabc47b98f7207fcc3393c315de615456d4a858ca653e40fa94df08c6118420083fd1c7e37045428e529903334c12041f5aa0e10049008cdf2a0e07d41fe81c3126931ae81c8f73055644c2613c7b90f461ec47424bc389ea14125cfc0d301fd072eb168e910395084e6608a7b1952138410949c980925b6204cc099173d0e362d6838c91cf0264163847904451ed623090e90a16118422e808301c61ed44738dd5009e3c14875825f2995239e3da81a50d151ed6473850b08ba020c07187b521ea40ac78290eb0c32532a473c6230d163ae43bf85b28f6b020c12f804e8e932424635464386b60e1a20cc7d3083113b673c8bee88a7195c14141a5834a1de4421879f0f4204542af92730c8613b422d8a530aa627242d2874908a63f3470d44ed89da06943d087d10ef2157c31088431d46020c3108eb92e9a15b46138bd889db04540d287a10f3e1e9c3e8855f24e613b43218083017e4fdc22e846101f6154cc1b89c90b4a1d24a1a85368c87020c080845d08c25a54b3a856d0b4a1d220d2c6430f6a069432994d129610696321840107fa0e048a481a51c81190e0d284ed0106194c05f827a89db020c84f804e834b157c08a88f30f1208dc70c863b045218840418393034a)))) (q (q (ReplayFast.packedGroup 6 0x14576820f09aa601463485790d2223a4636433b800a047e1e68c4e800b047c0028c710b062ca208fc0050b3652945ea87d5189e087419d822f083a106c9058c57023e316c16b90288677166ca528005189e2ca45bf812d028e34f45ea40058b36087459480d303b2001419d821d01a6529400e80fd0faa106c4a0841d08365bccb5485eb8daa1cba19dc21d01a6529400e80fd0faa106c4a0841d30420764007872f05965c049fc8e9b07c60cec0618a090be50cee76f8fe72526121a0ecc80b008a011c07e40058b362ca4002833b0dee034c10e80830bd6346c1c186d10596027457581d9124232f2368c68b066607642f9ce1502ce3c3a2f5cbef14810cee2f586cf01064b146e392c307c61f4c0d180d3043a03f4337847112825c041f680bf06762b3c0fb81d90d2227045c345eb81064b146e392c307c6068c069821d01fa02fc34085eb08e2347489a45eb97d21dfcb1681671df90016069821d010603f48eb84e50be61d4c0d192c30fa60f8c96280bf2e0200147f48be92e3e1dfc8e296050921001606980fd07da19bc4a086cf08e20e0c19d85eb159e0c84b54804914123f5c7ee86b5000917ce37b8fe90da21bdc7f48a250d1617ca512ccc12bca35c22cdc18f18c25b2464d859b174a051cb1c83d91fb60fcc1f487450fa228940fb870f0271289668f86910b572704683459b8432034c04181390b36602405a80b31232092471c459b9a3e034c683868109ba020c59482110432058c0278d1106fe1a4c0af8f5d03de06142d5451f8cfe3d720acc70f0d424a8c227922102b2166cc41451984f6013a28bc51f0a323f8c28b8fe88e731e3439c8784831b092c0c649519c3e25441818a24945f3c1481590f700661874a6d823521e220ac92e88cd145d1f9e3f394468a33147c28c8531225d1f0e44e96370ab507b678591291fc240d4891861d0f8504660f6811896a707b45a94b9d83da337a08fc1ed023d202e0f6880a8c8707b4321423d83da08f23f8c1ed0fe11f9e0f687e686e707b41b9405d83da0172363c1ed0d8d2da60f68d60888b07b42224b4583da30f2171c1ed05c52c660f68e96930f07b44c346e183da1b8204ec1ed01390eae0f683aa95d707b46ad485583da21521fbc1ed07ed237e0f688de937307b44dc459783da165a548c1ed1bfd2a060f68e608a6f07b429b4a3f83da28fa530c1ed163118f60f6863c8f6707b43d942f183da0bc214cc1ed053124fe0f6893e947707b45484a1783da2982030c1ed00c123460f688d0830f07b40c3493b83da24ea46cc1ed11b128360f68e80935f07b46cc487d83da21f24cac1ed132916360f6858c88ab07b422a426d83da09b2241c1ed0905266e0f68f66923b07b4813405783da015a48cc1ed133502060f68080921707b448548e783da37b2454c1ed22d521be0f68de690d307b47d6485183da43020dac1ed0369212e0f68e58907b07b485b481183da42f2362c1ed0d891f8e0f68dc28e4b07b439247c583da33723d7c1ed1ce51e560f68e248e5f07b4707471783da1cba381c1ed1c591b6e0f68d968dab07b445446c383da30320cac1ed0329196e0f686da8b3707b42cd463183da1b0a2efc1ed0cb5176e0f686308ba707b42ef457b83da174a28dc1ed0af5140e0f68502888f07b4223443383da10ca111c1ed0445080e0f68202840307b410041fd83da07f20fbc1ed03ed07be0f681ee87f3020c8f043c582ee2a021cbd44d09e6604218dd0cf07150b1e1e2804e858307b411582c082e705cc2d885b90b7e35ba070c1ed21aa008407041e5989e146c53d418db0661c5a0b8c96f272d05360f687ae818707b47408769199102fe0f683e707c6029c3e980bd28ea007470d814d01862f7c57e80bf06f2427c91780932e024a54a758efc829b07b41f383ed28ea029c1f187d3159e5a6c17485db0bf24534b9c40bf9c36029c3e98eb1045e02fc061c1ed14121da474040bf87c610443e980bf017a07b4208872122920bac2c68fb3066e026205fc1ed07060cdc390914905de163481d802107da034c163886e814f07b43e9825f06ee0df40a680e3043a4b1420d83b707c6030c4a58b3d161e2cfc57e8b1d0f8a1c0c16b80a70106612433780bf166a36b43b4878129fe15dc34990e31e062ce4a48867b23c62cec86b84f3087e0632053cafd161e2c7416b8ac1014e051c09786d51fae53fc7f440c38fa6053410e841b07c60edc96287e302a20fe410e837d069608442c186a5176e33f4096817505ae0c6c1968795072e21a44368811103207940b8819f018601ac9a947e386fa0ddc2c18ce8829b4b143f18afd14920df459e8ac1017a02a41ec883d09c64e4c7b785a90b622cec8fe84f31c622f840a6483d828e04bc79747e386fa160c54d86a5258a2edc05e80a9025a3cbc0a386a5176e0f6454d80a91aae51649c98f6f0af216a459184e71a9e113c279974514191cf609781471fb51c9e0418e6886370b5c1e18175063519862c194588ad310fc02643c58ca61bda098c3c515f904be0c9812f166e04c457e412f825a04bc654448583da1212258c7450eb9124e3b887751e1e3c1c245c2a91dd511e60f6891d05a23722229c1290b4a5e22211c9990fc510560f686210e5a1c9c32486db135e39521eec50f25c10d6e08d884a868b012caf042a183da37020cdceb70542) (q (ReplayFast.packedGroup 6 0x173405a8843016603cc43e86130d1e08640d980f101ea03fe39884f081eb2d4c37e8d9b140103c642180f301f24fe43b5877d16223d2c2af812316a6021c4bc9397181214dc48b80cb056e2f6a04dc09b08c200fa04dc0f1013617340e380f52cd6034c47f93f90abe1dac58895c704c103d6078809b038e210c2e6803f003a03d42cd409b810659ac8fb83e50432237c06a80f117123ecc06a83e5258a157c04d877f28b606949868515000a350c7c08d0681e303c471580832ce903c601f84d1258a16a42e585cd010659acb3a8dbd103e60643c080830ab63ec459b8ea91d5d00fe01f8064811f070c0fa403f807e0cb404781a10125023e01f832d01e2034405a831d26ba1f943bf8092807f0cb407f8103016600fc88d8e77012500fe07f832d016a0b5c4b981f3065e5034078836121560894785910b0212034c0fc808f0252049c86e90351fc2442c0c983010c3e0a6c01f90ff03924eb2094cfe1006a108408491230252147481a8287026e21fc87787d913b2014484a436183862f62197c32d27f2024a196c2190106041216bc60b0bfa42243448a12820708644f240ff8432279410c8065016a4b1416b80832cfa041404980ff1922210c4b981031a750ca661293128207157c141808304320f341b190e7205a08bcb6384710c4e242c3be871728161be207fc21900ca0f940c9877f0f06157c07f8e7903422824ba492590b1a154406a81d681ff34ec46580d5128a040c07f858d250e39e412f8a4a85af279468242b58c46146c1c942498a7e1afc502420f8d8e620c379409f813e21a42b281ee840f1ddc34541a1834a334a0a7d76f195e1a0c66a414b803a08641a940c399921dd406140eb8eaa148c798408583060f840e7407995da01e40428c6106c6313a042caed00f2313c1a580eb23ba2dfc0968147010a001453883d91fb60f8c62d811f82ea05bc10340eb98a21f5403c834b26022dfc6398c6f000a4f345384079800a29c403c8c67023e31840758b7f02964b14639414b823e31840028a7115da1f042dd814b17aa01b490b414b92363142075cc4f000a29c405585bd15da0834096814b01d6077c0d087cb18dd052e57685bd0ff64a3c0cb411f989e047c0a78677041e31b40428c510e1e0014538818f18de052cbdc8c730d2205f63e8879903ed053e5769077023e09242d48c51031e1c3c0a7817d029631cc3e887450f0a263c0fb414b800a052c538417d810a1f3c002817d14e1053e0028a71023e02143e78c5b029e05f663480c727c6319a0a7cc510e1e00145388aed041a047c203887510ba26842578a8d2546113c62b8c6f029e13d416b90e3065a0ca486c867b0cf21c1c382817c84930014538811f278a31ba107c57915d9052e5148c66810b0014538807989be319a002c079000a02145ea814b079a2f8a0a5cad9041e30c460b84d51846058c09a4085800a0924041808507a620540a584e5056a2bb42c1974d18e261f483b42b582c62f220a5c005049202141e9881502960ad443c88c1065e4fc46a4432f87a62054bff4085829600141248361081a0cbc042440d98e631a41ea867f1c0d0d860a582490106001406a84e506c259ec5bf4361810a058c26e8bc8856b1f34207840d16a9021615a821706c2058c04283d5138616ec5e44361888e0f544918360888f270c70390011a6d0d861ea8b5506da0ad4be8432f89ba5ffa0a5c2490296137403c83610106063c3cc814d18ce1a84bff4227845e089a0eac5791a81052e12481d50d02052a0eac0050492085c0ea88d282970d843e8818f000a01e40418405166e0db475785a9009e052c3cc832e86c3001403c8083080a2f3a1a9c1010d160cee0498104856b1a04b694249800a2d441b6808300f2063c12489072d9616a402782b51ae6052c3cc87d1065f34743c242b599863512124cb5718de058c5de8d4483ab0d841b68b0082971cc40274079800a063c19d807903aa09d40a541d58296188c39892d30d36101463f414b8106052c32981d508c2040462a8cac83ab40ac311825f21d24b841e686f717d253c40ea90e70eea212c28d8e6902f5052e1a58447048e17ca03cc33b000a063c1a98065031e001419d80830492052c03c835308e209242d082470bbe0ad40eb847102c63eac265942b0a0a59741cd8fdb21ce441c87c91011e0e043431642b586a611c412485a1048e177c0eb84cb2cba0ad419745df856a43ba2d0c4710be5111e3938b13069a2c021a9c0790492101404184e508e25e842788b42856b10143298352849301e40698219056a020cb47966b08e259f405980b52e021344123824912323f344cc85df123a111c3d285a1108a43cc4a884b6908b101432988048f4b08647e6891d016a266448c85df0b5207244228b010e4e55422cdc219130603e451d42b58432034c0c189210492166c06b81d913be0ad4015891d0f49166e4908249048e08dc10c80d308d601e412f80e307ca0764041966b2cfa246434589cb09ca4c3c23086531baa23e42cd492181061f26238827a80f30edc03c87c9049d01e62028cf512420edc06b8079049f0f341ea8cc480f30864069824f240e59ac48e807892430f4c1e68b868f93034c96982cb27f23822393c36306ae31f2368c12f175d17ce06992d30e4e0b2a2cdcb010d4a1f2463e433b8676319c63784dd0d02) (ReplayFast.packedGroup 6 0xf940ca8057285626dc043418383d65ba416840878306021c6514195807e05fc0c183e5010e015c6518123908226da02bc17f026e4b141c0803f07ca048c0ca8a0924b20cdc19a856b17461f1402b84c309cd065609b92c50702048c34f89650b9a11642a9418382fe0f9409b8123258a1de43b681830f621b8450483810e3625920c1c17f007e1f8cc00824082ff021c47f80f1826e00fc1c540df86525d22043c08707ca060c92c817f01e2072498d8137024600fc3a98193032a069c06f84e724b207e4260856f1401037e92c851700ba180c54f905b01be53ac5a6849b214d06560488d90830705fc048803f1b22048c04381c901e2002c12f8193027505fe043813702464b14454838102be0cd4507413b9baa292a043c0f10f1a5b5c09b8123258a0e0434f8087184a0eba078c137007e04ec0788779071504ee09b803f19e103c601f80f10816196c6b5824081e304dc01f92c50eda06f407881f704823644755857a81e3600407841378ca6002a091c00b04f2048c005803f113204dc410864f0c921cac0e38a80826f048c04788ff001609d409181c72c564c6c0dc83e5011e00fc96283811f664bc45ce945b0c0e571c1a48b1f03f23a94ac088351b62139c4db8424825322748fe4123807e090431495b1009600fc44c8753266628d4285813f3002157c4e98eb9131a2c0ca0689b72b8e44a481a911b21ba44948918f3130c6572a078c03f0481002e53f800a813706ac0c18dca8017002c04d81c72c56115c01f8899258a0dfc21583868137115c962878f070d019e7d985a9007e4b144328ca31c1611843e1400b88ae026c5cc800b258a0dfc04d8339070e1cac3e88067007e226409b400ba58a0dfc04d80cb066618ec1c387d10e3e0c8400e806707ca00fc44c8753032607040de82851d9e2e646358fb3196241b46ae92f1044233ec31288e520523d8c78184970015026e96283870e560dfc03383e5007e1d4c0c980f1069249646fc812903d607040de82850136257c120805d08b6274c091409b8fa258ac3c2809b1f6504a6962838706fe019c1f2872b01e20d2492c8df90fa200fc44c8129026f1e643c281f703922e5a094d2c5070e1f441bf806707ca00fc3c1911719020a144af8241092a073451b845b13a607cc091c4c9153d03c696283870fa20dfc07892c506fe0cd4504815f03f207a41c3872b0fa20d2c033803f1132048c3cc878503ee07243488cb120da14ac10941238b9a25342a6962b0329042616186c2820715ec6c840cb94120ccc5f7409b8f5238f404c82d080cf019c04d92c512ba032c3e880f1a22e4fda04dc09b00ce267c07885a90206334c25b980b0e862c0486796b2820703c42d4801d258a2f3c20580670fa2196c6b5855281e3026c03392c501e217348799103070e2f7470c8ff481e300fc747801d00ce267c962819319a64a1c07881031fca443c6d28f0c8207172c07ac55f0a0d03c6669899f26262194457409b80ce267c96281d3117a2f342d485cd2c6e026c07886291d7103c65ca89671fbe134429988ae813725ec654406791fe019c3c685cb1c125b5c01f92c52c9e02ec0248e8f0dfa38248f2809b0fa212c46d5409b8f1a16a44cf88651c260dbc45793130e42141a033c8ff23ca57cc74f989a80bb40d47f08b0d225100fe01f809b01e602cc07c8219258a019c07a86ed00ba070c0d581fd10863f3403086d512fe146202ec06701ea1ba4376805d01e200fc04d80f3016602d410c92c513da16340818381070e04240f788a902fe210ca048fcd049a24f2084d2c500ce03d437681030702026c07880b3016a00fcc5c868f067a1dd43b486050c164224b3b81f6820700fc04d806701ea1ba407886ed01f24b1402780f3016602d407c82192eb2118422e87b525ce152ca1a868f11522fca07ac05d00ce03c401f809b01e602cc05a8219258a1e3404788a901ea58ac07980f908e22d4c32183350d1e38743e890890e8626c207ac09b007e03cc02e80f10f1a22a40d883e5011e58ac98d80b3016a03e410c92c501ea180430385f90c1e58b454086130d1e4e5c97389ab14c214dc4a8855881eb026c01f80f901ea013a07fc03d027503d604d80b300ba02d401f80f30432023c03380f92eb2118451f405d80ce069401f809b0abe019c07880b3016a4b143bf881103a21bb4421945b08c203d43ee805c81eb0864a05881101ea1c6cb0c40f587024b9c3da406781e200fc04d80f301f2029410c92c503b241fc0338cd30abe163407f881114fa1ca4278406781e2086483f803f013603cc0ec80b3016a03e4962875300ce1e34b1581b1115203d4309868f14c22d4c08185f50bee17e4b1688e7272e30243e480cb122e282428b8a2e82074b14033803f013602cc05a80f301e21e34454821903b203d4347907f14c2029422080ff94125d240028ca91982326ca328c8c81eb17f4116844114125d244d94067807e026c07c92c500ce08ac2fe860f0df2286407a80cb06fe05ea07ac843045a08a4061898480cf03c410c907f007e026c07980b3016a03e496280f50d1e07bc454817f13323054a0495a9127a414c033825311aa25fa07ac09b01e2086483f92c501ea00fc04d80f901fd03d65f4838125ce58b40bd40f1807e026c07980b3016a07242e6887d1086184c50092c5007e026c07c81c9038a))) (q (ReplayFast.packedGroup 6 0x20440fc87b101bd03fe047800b010e189c3bf877d007e2204b9b81d101bf15c45218bd8817301744b2408f8016021c3138771007e22647fa8669240e1b044c3408780164b1404380b90dda037c078808f12ca35d402d83cd04624412047c00b010e037c07891e501721bb4962808f1cbe4b9c91b943516d614ec4f7845d0eb1023e05c80df007e4e64005808701e2479447f86ed011e4b141c0923702be50d4a6a853b110203fc235818313de117441a89611d6238044db83cd21fd03fe04a94eb048e595206fc00b01721bb4374850b011e021c12f803f258a1e84a0489f1026e03fc38d92e705d62b1c0bd8d8f01bd03fe962803f0016021c04780b90dda50243d089f1026e0edc5238d750df6016c9ce88791002065407f92e7154209c43438a3d0a1228b20cac23121e904de3d487a107021b8438d89651aea1bec09b91fc80b7016c0bfc5790b06349a09dd0e320760c047f341378d0202b4871903b1eea0c040e18fe681ff359c271837106ca2c1a078c7750ed207da06fcac721e643d481590e90386129c6c68ed2817303c40478087001603fc05c809501be074a05cc021003200440058fb323ca2d340de809701221dd43b4857b059e516c36281f71df202e4464860d1be903fe043800b01fe037c8f240ff81fe021c005803f11320a5c2ff899517d103fe047808700164b14903940d07ca27c483f85ef012a1f445f482950306508c9738e5e81eb3ecc0e191e481e300fc0788aa311fd03c6005808701bf1dd43b4806681bb1b5413d408f810e002c3b987670b9a019a043c03f011e139c043808f007e03c2043c0dd2d6a023c005803f1132037c4ba977509ce021a06fc00b01ba023c01f960509ce1e2c0e180a5076e002c01f92c500ae3a3cbc3945b2e1a02e48328d371a0e21c454940dd8016188c3c080d9037e07148f2800b007e2264b9e866d0396354c4b740d98f0223fa047c00b0c4600fc44c86a112fa1b04903977501b21e040478b4e81b3002c01f88990c4625f436086bf0c6a1a6436e878b01ba070c0d880d900921184996845b1b0e132206ec6a1001600fc44c862312fa1b0490397751f650366907803f1132002c350973d281a1a7434c86dd131e4b1404783b7039202e4402890f19f23632047c6a12e7a4792043c9b7122501fe03f8eb3205d01fe020803d1fb9019e10189ae80bb11d417e8b491f75015e02b912717f644c202bc057221612848874057893a4152005c08f00ba07140e3808700fe036406e860700ce181c02e811b011e06bc0dd808700ae002ca0682e505425dc429b40dd838a071c2e695c711fe50344a7946681b3098447f407f81b2023c02e81af037607140e385cd010e015c00580dd00fe481c91e85370ba607e42ed88bc80ff48dc03f40dd81b2023c02e85cd010e181c39f87130d9a0374a06894f0529037691b943681b3023c02e81c5038e172c043985d184a181c9038067852622f202ec08f0b9a172c2d4808700ae002c01f87530326019c3c1876b0eee157c185886501b2017461285010a0e2f9491e801b1d1e32dc64a838e80bb4c4c230805c81b3330403c8ca914f602b4b19406780ce015c5f74067811e03640e483b700cd03660058057010e023c2e686510616208435291e511fe06cc8f68dbb01be377a047c08f00ae021c9628bef01ba036407a89d328b6118c32b8afb15f22b8c9ca8b0481eb023c02b803f010e4b145f780dd01b25d2407a9259241e069c65f8cf503c903d604792870016097c0c98a4a81bb023c02b800b007e22643c6813707ca2fbc06e80f524b20c5a07ac057011e00fc043878d17de0f941db920f0a2e153448740dd807e021c962889900161e341f28057026e0374174802105224b9c0bd40dd811e015c01f92c51132002c5f781370ea6064c97390f321ee40ac7ec90d30c3a14c407f40d9a81a0f94a3481d2811f036406e808f007e139c078c9b71945036606c80dd011e00fc44c800b00ae04dc962846301e9036606e878d037206b4047803f1132002c02b8137010e4b1407880d903de14dc13d833f129e03d429e845b08c2189485940f5913a308456340f1810e03743c6931b07ca023cb1582911c5d0376310973701e2070c07a803f113249cc41a80dd01b22fd499993f5150903d601f80f50e8a0f9418d40f5810e4fa401f84e7136e2f640e18a36810f021c02b800b01ea1ec43d1962b0d3610b40ca813b2722238412384951a2a0d0a09dc0f500ae1a8401f92c51cce4b9cb48817e81eb04ec07a41958e8a581a09dc08700ae002c9cf82472636102c1f28ddc826f1f444d640f58016194c09b80f500ae4b14973813b03862b1a09dd2c525ce04dc07a83e5010e00fc09d82e905d600844f98607124904ee02b80870016097c01f8193027605ec6c78ac6826f03d41f2800b258a1f8c6ee824b026e4b9c01f855f0e3a065427393f91f55065602b803f303605fe4db90ee81eb021c005803f032a1e32043c17f0382132c04385cd0b9600fc3a98193136e43fc81a8c83055253f4747912701ea01720e0c5cb2c6e3eac435417f8b9a172c01f817f0fa2139c4f1844f140105fe01f800b010e05fc0cac653071505fe01f800b010e22643c3873f0e82301a043c05700164b140e48783010e3254329824725ce2b1a043c3e5285600fc4db87830392328a02bc03f02fe) (q (ReplayFast.packedGroup 6 0x7400d824d0e621cac20887d50e3e005407e80b5081211847d88d1d009a11e441e96890d6e3a0ca23816107c60ae47d38004809b097c00e8461250e3e3c534968109ca10e42cb888314122334a6c822121c61d4c0a7401581ae006c06484e7049a257c008872b285e00546f18fb32f2a1ae200ad42f04be0074126873114d211847c7852712be191c32680150022134439587d5009a5a340ca8d89201a35742a9860d0c89035e064825f003a006c12687310822041406b904f024600444e281911a3a3eca0c8c01304be00740248467089e3a3445480bc8247097c82784111a3a097c00e80c1020a21942f0900d2d1a048c2f783e10402282206bc25f003a032400d824d0182104408289b68193032400d825f003a1f5412684110322079c06b87ab058a1cbc2f58d3b001e5aa492d9691146d035e12f87d500360934208819116d2035c11141e7832246ec12990ba83230954005819081af07cc0f887ab0fce488a064c25f003a013c12f801b0faa104406b83e10496095c0f980c903cd095e12f801b08222da2125c8c72f2e17aa06bc01b08221f5416480d703cf1cc450440d784be006c20887d501ae06b45b440d7859208a41f8819101ae28245ac922e81af1ca407886e50dd625ba064cb592bc61cbca23825a8037006c20b87d5083608740f5933704be347412f80c9245e545c47f40c9a3ca2e3c47f401b8faa106c0f3884300363a1c1d9401b84be007400d87d5019205349e9874d0e8a1a3425a88fe8193097c12b84170faa106c0f387ab0cda0ec4064973d1a3a24ba064c4170faa106c0f387ab0762097c00e801b07221cc410e8843285e035c68e824b24ba097c00e8a690e3e3e3c06489ff0d620b9c015802d257e258c18a87572075095e00d84170faa106c10e81eb03d24cdc00e80692a2e116c12088fe8037105c39587d50836079c91780190036164cb6182f114c9094e02f83e304a63eac12ac2570e060e9463b42538ce63a841d185ea849b097c22b403b807600d40208ed08497118447742478d6a0c14bf2423b8e5e250412a42318432502c4218fcd03a605045c0422597fe2b94573421f8fa21bb43cc81a50f09084e546953882fb1d4c345867f01ca0f7c79a40e59582160c4b68bb7176a1f2c10f8ac1042215e42bf8bb1175e05f45b6821301ca236c46e88c110f65b6c2078225174103960728bb7158215e45d8857f175e25b41098a15176903960728ac10af22ec45da86910d262412109c4d113f206320bec653176d03965db8213176a296c2718ac104221f2c03680e5175a1a4c9b8928c81cb2b040368bb509c62edc2bc8bb10e1e15fc5d7821112da2a34ba18b9109d213cc32e8bb316fa0394350817d177108963ea864d0e1e0df42d482250dda191c68e8d5c844b16a4006839709e606044d3421f8d4e2eda109c65316d9080eb1883db2592501a0eed11103ba44220fad3f9272d079608d94f483b3051c10c81d883831e8c3d88074837f2f7c3408be68377156c3359050832b48240ca41b3811614947ee41af863e47f20d3c93d06fd06560fb89a70905061e1558a1c82e344d414f90b080072404443880f084e40dc00182f7116e40a2070d127206a0aa46518de321fd02764df958080eb196c9fb40218c46016c07080750d821d14af48adb05de00849a891e480eb020c02d92c3030e1f4404e81e7001605c40809523070e097c36091f115b61be4070822d180e04043b987d10f46016c961800b01c6065404a89ef2d8201ec2f384931c0201d475883cd21f106561d986752cba5ec20c3c0e100b6020c8f2805b25861b041168731141a53c42428381032a1b7433681f682e302740f381e90f2a05c4070c09d03ce016c360822d0ee21d949fc83b312f21b8204ec05b0d82069c04e87710eca4fe40708187162a1a2204ec6c1034e016c8f2809d03f2024c2f785da813b02746aa41a795b6034c724418d89a6419a0b8c05b11fd0386116897d01aa0eaa02dc18d03061b043c0877f0016016c176899d00420384b6081ae80b7060c3c087750efe016c1f197b101c25cd4061969280b7063402d804f03061bb41c3405b801606340c186ed0de21b0477387810eea1dfc3b4822d2b2e069c06f819502e203c4926869112fa016c13d8657067e1e54141891280b75e84071819504be0d2c19983350f2a111402d85e71df23bf44d280751e7a3eea02dc45b197647f402d8d750d024dfa0d7c4610201069e00583e90efe17ba0cac337068209ea0c6c1830f021dfc04180df01c217bcbd841838d8253c407fc6c101fe1cc400e84f0826f2b2c55f836515750386360813705de008400982eb24b218ac06f8775001608b491b818d12de25f407084610ed21dd4242862b08821bb49418183043d0636360813705d61da43ba848509de03c437082f30682118c13d4183a84a0a448fe8d750df613847a3413781be0e6c7d940ff8ca653c206fc00b0179023e11d8258807f0b3c009956c80174b14005803f003a293c02740878eca1dc449f407b9f763f9c1548fda807f002c04386270efe1df401f8899011e074c8ff88bd0cd2037c3609201023630ac03d871917e218fc120834681bf021c334800b0efe1d943b8803f1132481c5f2829701be07dc4ba894e81bf19a431387b10d760634615408f801603fc043803f011e011cb6c877f0752) (ReplayFast.packedGroup 6 0x660449123206a449c3aa84631e1627d487786b3111e229422d911500a658742ab8f1721ba13ac2249095023636042c38589095e36d400c82ad2235022681a8089224a0914893824921de096c07b91290a461c8c3aa822111c62394442882f1b9e3c2c1388463221509c6020953e81ef40d4122912701ee14fc08e95f12f9d096e18782f5060e44a486e90ff0a7e1afc02d8a0284930914044903513ae44a44199125224e148c88582871106233415480eb053e43fc86e88b72155091612289d7023a1a2c00588330482020c08081a523d5091641990ef0112449481a910b0a42096caae92e122520c1c12490fe811309141388277050a44a481a90ef061e2264ad8910b00824b54310955d011234e47cf86b1146e18ec6ec4285ab62090213bc083269e0402138c539206a449c15496a121fd0986769825b84be00741fa4245a06a096c9ae82452215096e35f8539104509163b0911b224e196459594d50b0e599443f888908e602349a78f6e847f40d4095823f22a5026604c8f0a847f40d40958cb50602437411ac05b1465000686e82f7021604ac12f8f0b02ca40d4000910b0c3e335c9194099aa964452000d0351e1600c412f800101325832000d0dd000242541148f0b069608d419090350c3218748939129082a1a2c45392e6846b40d40b2803105ee042c12f823f2252091411a97e30bd2449c16e843b10a6449440685252bf9091612f8099905a1fccab1921c8003437417b810b04be0c8c0008f0b0062059402880992a3d000686e825f206a118c19182f7021604ac8858989104e20b44188107101a0b742f6824519ae05a40004259ac3a4db4143425582ca23c207dc0830f06106412a84f10c425cdc00581150c6207d471080fb12d5095e3db80e484ab070412a80750eee1dac310878310861df4318825727f2106404181152d925b2c500872511d2199c3778b1104b24ccc602425988ce36fc2b083bb07ae1a1467f4257859a095603a87770ed61214310878310861df43298e67208613bc334866709e20324983845f1f11094e4048e02848f40ec18190e2847b07f44db4063848e09dc12f922b00c63f6412982552056195c01e823c84ab091c12f922b00c6094c8158ad725c243a211ecf0508b61184875974d21de552c3f687ef0fb620a411a85e51bae12bc4db4063a456018c1fc804e80c709dc1298063245608a4329865104be045c0f481f104ae057c29b823d0096116c01597990d8e181c1468036847b40ac0fc81e904aa43a42b192e10a42119c28590f3047a01d45634257a056095c12a90e92a864b8429390f684af1184ba690fb21dd095681590f107ba43a2129c06303d207e4129833f2456091c0f882771aaa33cc329845d2e9a2fbc48e82ed0d920ba46aa825524962a4401c425587160ecc2258ac684a7095412382532456194c5638dad1d8109569158a1a84a748ac12981171b19094e031922b03f207a4129924b089616ca129d22b1b19092e31d8229132a3842123c01d2456013a0dcc1ad037207ba115c4df1a8908961b8836d1ae2194c618420791863fbc23f8f552e1207ba0b6c16d253a100a100c7d11299015602a8db70c8107f64e99801098d07ee2508489223d079e059868f1151066e1c68c1b0b7631020cac4e31ab1048e7e1885e8173117405c40fb844a249c6d482b081731a2c05c877f034a1a2c07d800b028d03ee04184610d162a1403a80b9009e194c31086890cce1dfcba481a3032902e623086210d12199c345855f00ea079c408800b0106013c32981a327f253c405c819b01ca30847c183d91d6102e6041804f0ca603ec07989cf0f6a09ec9738123286a02e20f3c68b034a020c345846100ea002c0a3830b2e9231d20cac805091d06464aa8386829b0c3c3cd4123868222aa03ac075010610ec7068075020a38cc0a38075248e10ec04184f11c66301203ac68b01ae18849fc820700ea1c44387814d0016048a0a6c46509e1048e34486672e6e1a2c3b5855f040e491c273889904822bbcad887f10bba07cc2c7843f1b0d0416005868a81bf4fd4610803881af0b3434540c988c6013a04cc831020e39aca25408583e61d3a026c45d0acd006e10a87b8802b037c345401384360212008d4eb11bd003e0078011002600540498064802b006c064800f0022004c12f801d049a03043ea872b0132097c00e8fb32d1a1784806401384be3474126401184be093468e80c904be007400d824d0e6229a42308f8f0a4e003c3ea872b0132101400880f32d1a378c2a98b29252a3bf2008c01b049a003c3ea872b01323eca007c0c904be007400d824d0e6229a439584110faa1c7c06b800f00223e3c2938013002a0b2c12f801d14d23e3c293841108ba013449d859709ea0f8c272868b0f663eca026c25f003a29a44c986b5048e00b4775901d1f765fbc10081fd2496287400582a5184e40ea016c6b50082252200ac7ab0faa1c7c1158479152219b422e89ff0d620054504807f257d0056405820103f659a490580db0531004e12f801b049a1cac00987e311b1004e00d80c905a2097c00e814d1c7a093420887d507561cc400880d70e3e1934323801311321e644d38fb304be0074398968d1bc640342a985ae8027097c00e8a691f1e149c07e82e300fe0132008c46101ad003e01680130022003c06b80c904be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7400580e50e8a252c6d990cf024209042d489e105762c9208ac00b167a1f2c4a580e502ea045437686e50dd62bf40978b37078616e4496913b050608a42278bc8822b03941058175167a1f2c4a58115166e16e40a18db3076e2bf409792d7125a4a3c268913b050621cc04180d528c249ac592414381ca04541e381430e7a03920a1c121166e1e0c36b411581ca0e244a58799048a0f1c08a88b302860fa208acb3d0b5204549c98a48828704843c1870b0a92294c0a1915909e2102411a424592961e640728b3d1b6637441db85a904922c944da9393149252941224249871210141f44245801e2b5211fd5c70db108d6090824080873a3c021422992fa22c2110ca8709c6339a0fec65301910486230812083db002c722418999962a6a0b5cb3d166a381c59241538506160c3ef4121822200044db845b03f9044631486890c163ae42af868b0002020c4a28101161206848f685470efe1dc41418d3b00ba195c97a8b1682170fac07bc00b07d103ae7fd8b6506ca2c2a070c3ff2256143c88740cb95960d8c5d440c18cda19c41114099acd247f2044c6e70581021e50d814d0ea240f2039cf39206640bc4498900807733dc44c8e42805f00ec1f78ef1005e3d02038c73907e501560ba943880a3032c5794041b0ea260427b84cc807b0e7426486bf0d82251a01bc6c7140100ce7ed8ff7061a0bdc8204019865625a2000c0330002118c7854001807a005c7f0803721de006489480330c5601acbac80010d8209ec31d83930082448c29d862b1c82360c92c826d00b60eb2020c03721de005c66790351fc200c40b480330a2604346f085e9100e487201ec03308c6013c01bc033003244a4398803706d200cc2318f0b003244a401b80171fc2059c81a823f212a0e148938a1711b100de00b8fe10066118c7858167003244a481a8731047e097c13a9095194e0e143f691270fb649cc485845b222a495402a855522461afc29d89bb18c6141428081890242114a019c0171fc200cc01b8169003a09e48774037802e335c885803d21de333c0198037206900f681a8033003244a400b8cd722163f8439882791116437411a8a3321fe021c9f540378f4e4b82019c0171fc23c2c0b38cd72216006489490351ad2425401990ef199e0af2019c6230e6217c200cc0171fc240d418c861d0032442c019803700823c2c0608167007901063d38036807b18bcbfb90dd0d96448a01bc0192216005c7f08da3206900ce00c910b206a005c7f0852b21de557400b8fe121de40d4295801922160c6415e87a71e15006623190350c3a005c7f083190d9e3c2c0b3801921de0fd4b068723159a20ac0f6800110c60dd492e4019802e3c2c3678af704ea006438f83688033005c7f08167206a187418c803d0a560ef489186cb21ba042c6d094d8802f022489180170a1e1434019910a802f02248919035002e449400c90ef006e010489486b30c3a1c8c11086df1e16238c2318885050e442a020d035002e449400c90ef006e0224891804121ba01448858259222a0af422f8f0a80a3005c89285450c4656c48f68ca2808340d400b9125003243bc01b935d2b760d6c885905104c100de18782f5060e44a486e90ff0c4615144264019808200645698017224a0224233803704ea01c49508545143d00de88590350c3e3c2c84a80c100a2557c071803680e309d449b889b254205ac262824b143d010600b8033aa22449200cc017224a022481a801904be09d4970910b0096150c22d91ab1ebd006600b9125006643fc0e38b9f002e449401990ff038e022400c8ad3206a442c970846d01821d4c31d83f3082207fc01bc24101c100ce81a8017224a0064894861d0112448c3598ad31e1600cc36f8f2d224e188438f89568067238c44295d1221656c49f540198a8a1cc470840178112448c81a8019221600cc31180170e62010414392e1006e097c87f895727d501060198017206a0064885808922460a1c01b90ff05f6437408d8a330016493c641403790fe228411a90dd1892161c01b95cb215637c488d403780821a2c01b40418efe00de14f9126802f00cc31190350032442c02090ef002e3c2c1fa82bd02de0a1c17a83071ad2221c86e90ff212a1fd4116811b0d824804ae4805b1bde0d0404c839f2c2e3bb4396863c802f43bc01986230112448c81a8045002e0bd418390dd21fe046c36092011bde00dc190844d08be42547cf826f2229005e041804501c249cc01986230032442c2d48089224640d488d85e705b23b4c86e825f1f3e046c360863b002e0942019d0350032442c2d48089224644a4359803321de0c3c39182211ca23c2c4d485e7008a020cb6c403395a60064894910b206a3c2cae88883119a00cc86e80eb1e6208a48934033a06a44a404491230032442c78595d111062334c3790ff0b52152408d95f11946046caf88065048100660449123206a006464e912908c61acc7858033044243bc07b9095018201441228a1f148a116c88a85571e2e18cc38096ff1122393c0a982b90fea044451c807300e242ac14e83fa848b44a4a6d82298ea61a2a110c61d061e1c8ca6e8dce81ef18ec1148625009609d434585032552002c479870d0726578436640198096006444a9128803340d489386190112448c36787550032238c154851121fe287c08d924b1945) (ReplayFast.packedGroup 6 0x322c2d485bd16ea3e943a180f51ba2545207acab901ea1d0c2bc8b7309e6276c2d194870f6223a46dc40f596ee19dc55c8a5706ce4f842598b6f16ce385c2798937089e52cc21740db8b06028a05dc2750ca23a52030c00b0d16011c03080bb038602548f24061812201840e18843035606dc02380b30f2a03e42388105022e1a3c900802b0daa1cc41c080db0fd1024603081c3108606ac023826b01221e543478e7b01ea0426007837e81eb009c1bf409184d61d8a030c109038607140db81ef03da02445698001008e070c0db81c50212502c42180f517ea01844db898b0ca625fa07ac00b012a1a2c07a41ed8386042442181ff03da0184135c00b012a236407a41ff838607140db81ef9cfe08c20f6c047036e06ac0e18843038a0424a05809106fe06be12d81a79c86262c04b868f03dd02460e181b7038a0424a058843008e024413c841b0f46069c03080b330aa096a0d3c843099a119c5f8847104b5024600b81090386210c0488047036e0714a058973131626da048c091036e06ac0e1884303de069c1c1815f06720cf40ad8335139a43ec17f8964812306dc0d581c3038a04240238547012207bc32f88430706057c3478097012a07b40d740918212151c00e81c3108602440308466821309ac08481a78386197a084c1b7008e09bc135872b008e06dc13681c3108615ec0d3954106fe0efc1bd810903fe32048f241a78e5646ac31d81a684df07e4405426d8ca609ae02394e119f228040e1804717f22092130c05d1466267a12dc9b7000109663038ee510dd01561e18054833f07a40cf403f8a7600fa100c6ed040103fe37680fe84a3016cb0b424d8f9a103a125c60f13cd09264288392848b4a1c525423f8efe069211ac495039508a639a900683c31ec422841db8c460dca0cfc1f9168905f62978551000905ae17c83111f7904c67f490e505ee2542097c0a914ed02be05680af14bd028e0518c42817f21249f881df140e22ea051c0bf188e028c5bc83df27e6307a05fc0a316f202fc2de8c1e817f310c0518b79025e29b405f9392825f04bc62180a316f204c446289fd09a2135c61d8085185104c643d938d03c23042097cc031886028c5bc8df7183d02fe1ec86a48147028c60880bf0016311c1ea98ad1385028e051812f07b61a92097cc1f0d061d4ca028c1f076e0f841f38c03188e1f0434185bb298623ec46080bf15be084405240d58b765ea205fcc4309ba307a052c7c12f79028e0058c46810b0354041844f0f261abc233965d2f9101c659e8071168202140be807116822cf433f80a3017e44ec04280a5164902fe10c819f010a2c9405f80a5a8c221dc46b86a91679028e038812f168102160388b41167a19fc0988a4904522ba40b58085014a4f847d58b34810b05ac0388b41167a04c452493cd01ca086c33f8235163a0f2439d93690a5a50cc59b95570b52061411f8afd04522ba489d868b12960734042814103de028c5fa868f0daa2c3c16991608147252c0988a49167a01c45a08235163a0f24a198b370cfe1cec9b485a9279a03941148ae9010a05ac29680a308d211dc1358b3482d701c45a08b3d026229249e680e50cfe08d458e83c90e764da42d4852d15fa08a4574821b0d164bc49d5879f02d6076c56a423584522ba40388b41167a04c452493cd01ca252c1228289046a16a42db801318be2cdc6b28bf4846b01c45a08b3d026208d4524424580e22d0459e813114924f3407287eb0a5a08d6a228afc845301c45a08b3d026229249e680e5227619fc34a8847113e170413e8b1d0fd614b2098c07116822cf433f868b043a08a4a52819f0416039457e83db220a0f8458e8131113e5094574422980e22d0459e867f0d162b540ed8afc84170f7c10585bf0cfe147c3cb8f9a833f13444f2828282d701c4a1294a3241604c20b1c33b020104be1ed8afc817f01c45a083d115f901c60388163167a02fc59287cd14b204bc524913b001603941e9938d13d202a49c9887903be0f142d491fd0dde206459d819f09e6352a097c071167e058c59e80bf164a1f3400580e507a64e3443c88c10afa2cdc8fe812f050605ac933867714462cea097c12f038223a20b1c071017e30840b18381017e2c9459f857716721c6c0af8b3d25461a1459a4163817e30845928afd079a002c873805b0efe363470d8ac6825f020c06a84e511d2058c22787930f6258ac34c84510a6a119a05fc0bf15aa04545248071167e2cf405391dd01ca02f405482a31eca2cd410985d6822b029c0d140bf817e093412f87d32586106c89d81e90002139c0388b3f0aee2ce4a8092a2817f093405f8379001d02fe57e822f07ce0394126841104be007405f83e304be5154524914911be3eca038c00b1296039408a8b1d00e204bc3768afd166e16e40f08b25079e270c5e484d10506263cc11412f80e2045458e81e1164a01c4072894b07a604bc33b855f02d61884751412f81ca2c941e980710106045458e87450fa2252c3c285a91386134414180d509e211c45a981910c9a040458483f712fa3a64077cfc51cb901c603880e50dda2bf40a3812f01de050e1ec8fda81df0394376812f028e2cdc3c08a4901ca02f405485b91e6d01c689d8a49022a2c7400580e5167a1f2c3e88143076e0f8c592939301de16a40358071046a13c20a1d13b022a)) (q (ReplayFast.packedGroup 6 0x48c2aa93cd272616a40b994b30ca602941144123978e401ca0c4111876e0154271814702222e6c0918bc70e7603540734123970e138c3e5870f080a2ca43ea86530f322dc40fb806d228a08bc348883b0d5904460888055080a2ca4271815f191a3364096835102a23f643fe812282bf01543e583b702ea062a091c37d17f904461bc93ba81ff015408b8a5d01fe2aac0918aa70222082c0af987d153d048e2028e0481ff045c0a38a7b02224534c5f823701fe0142088ca7b080a2ca4544835102220df40848a66822f086c0c087d5266e10145948055022e0f9c09180a50b76039a052c405165201b402a84e30af235b40528d63151a003a091c06d0f96485c073411780aa1014594820d0436045c1db83e72946015461a81232831045e27184fb06fa2f8c0058c350cfe0f6ca0c91db0b52045c6174181923610740078a66819b01b4714405583022f140668aa90152051c71b805483032d440d081808357086c3ea891b083a4c040d2c1090021068610d96cb03421074008810908ad068632996ca8303347c66080e7030203341158aa8832f085440e40cd8342065c10c80330106039c5a880050422002c0b18d731d12134427287c10b76178c6af913111721a5c06685cf252e078c15f8d0104fa1faa0d0cb511a3e33041b181a0830349b40c041a1832e0864019808301ce002c0b18d7309a2330a0cbcb51032e06841128d1e832f065c68f81a1843a001415c96cb16ae5294304801110aa33b411c8e37028e3f2a0cbcb512dea2f14073808503ae4f94660408589ca02120c5c17901cd06060058d7282d74e8c9d583e882a70f043a28808829719fc6f94111828e29347ec40e781ce01c4329818081e3136c94640e780e200740a58c170222341c1b68f0501ce0dfc0a9803301e1054e3e7807106da2a4c853891f17922a3469b4111803a052c0888d4901cf002c0734111982e1bbc0a9811082971bbc60b807100da2a4c0a58d0702a75adc007414b8dde305c038806d15263514002806b049a21dc46b833109a2075cba6987d03a904463a98a93182e0074038806d0d1603c67448f0e81cf1b440a38ede81b7160c03840b980fa471444e408b811606cc88740ad8ca600cc722800b1b5a192c31181c10db630ac49c4091824202e203ec091083d010e2328001010611944db845f01b6010c056846300f9036e44c811127ed01f64db946f18323cfa021c465010626dc22f8899003a01f402140c79a9a138c54a40ad88ca020c05689b708be51bc22684af08c601c400e865304f2516442d835f04260882056c4650001029606386930035024630681dc8027086c009809125e5004600896d480ab02f4797401180aa31143e0801114d6085460e8585090e03d405680a5017e22ec4628b77107e233c43d80db0566510c49894c304fa30fc60787eb180102fe2df80be81b731141ed8be680ab0154607800b16ee0f4ca3080db10f1015602a814b002229ac60e80ad01ea0f9c07340559ea21bb40088a6b0b5217342e38c1d0b0a2ddc61f817701e2052c1db83e302f227ec5f38c010f2221b44da805482973d443e8899115ba1e640b5925e81e32ddc2d489e1181d036e0088a6b183a161407a89fa80ab01545fb40118022054c0c58c0e8023036c5bb8011188a2b7426885bf27e222ec9478c1d032e2f9a06dc011188a054c6078add01b60edc1f08c010e7603c4268821127663072078c0110295036e0a98c0f043a2b7420d87d501b50046008800b16ed00460a98c0f17ce2b741ec812d002210640138fda80232b740a98c0f17ce04b40c996d507c630040788bd704fe00420c5c21d003a05f6019816280231f4c10e801d2d2600440138fce81e30f8c3e980d3003a5a4c92d802728ea5c0411b8929047603c402840d1843207cc06780d117ea07320a9cadd0b06028c713815318720d2c4c88c1d01ea241cb6a84d113f25b1a0a9c57915b904462fb86070cce0e7207dc4dd2cfd03de22d8461006608f2073c0bd1ee502e6019824080cb127c3c440338066019405c877f14c50196019862101064fe407180b90e62391403287710016008412f8275263e4b0cb4080e709ca118422e89b90782142c8168f0721f237141198d7e81cf210c01980b90e623914032802125860e049fc931f04ea002c31080832e9a040405d86070cce3a8c1e094751bd604447e340b99c4600ca032ce4b00671a2c07d80650066069405c800b0832051c1e0830b0e8a433c34f40b9839e49cc032868b01f600cc0d081a50172367c54240338d16019407d87710eca00cc60a806680671a2c032841901f6002c0e79273108602e4310808327f2087c374897901ce07d41f694751c3600cc1e08b0925e900ce019818b087e367c610815322dd00ce7ed95a9006634ec8b790bf04aa3c82032c0b900ca1a2c07b83e301f60f94bd080b90efe08fc0d583b701064fe433b927303424e8c584982d151614bc0be8bef198228c464d40f78d1603dc0d1868a839f02e403241ab817201943bf81a52d31066e5978ba7025a32820c2c695300906062c18d4682d71c3c3768dab038207da097c257307e04ba098c95102620c3c0b540f985aa2d82078c2b9031e25d407840f581ea002c07c41178436061425c8061039d03e607a8123033616ec4cb8ae10b063ea405184f32c9a060432689a681eb) (q (ReplayFast.packedGroup 6 0x299200bc0a7004e3ec4006c7d5001a4cdc0a3400d882e003400b8399013d003620b837d004e029c52980bb02920de42a4925d01221e3400b84650e561f54421864d09ce191c22e80c31206017c910805d01961ffc006824b134e25f411140cb98f631346578a7711462f7a02ec40100b9030e43784bd036902ee030924e802f005c013c021082d005e20b802706f20df44bb800f064a005a013c027082e046c04883790cbe50dc92785ee804f450c1be82ff0e12009c0078584804f0df401340a7882e0df41bc80a70176009e08480268177105c23080910e621e3c053837d06f21f540079337002e1cdc19283450b85029e0538417013e25dc05e837906fa1004c5c8102814f1f5495d87d519de105c04fc09111fd01a6590813706d6032a033d84923fa12042ad405d82822d72025c5d1156500de2dd80708057059c7ec40138c461cc42f8989b0cc6195431b97390056210c00993451c22076c16f89cf111a152a010c021005600dc9618066806f0174015873126b600dc9ae845b2cd209844b24037813e0084398802b0c4617c49ad95451466017401b8013012201a422e966912ca012c14a8297285e27dc05c4069805628cc39886230be200dc04f875f0122258202ec7310dee1cc431186f900421f4c01587310d7e1aec6908a0080431cc40108cf90e62188cb9080218e620e040158a4f013e09d401b806900421d7c56988430e620244311805d2e9a0d244ad94090a82258202eca4f04ea01a40108b1f013e1cc4569802b10860244311845d2f3e2594053834912b636bc02e40a783d207e4b4a844b00b9027e015809981224792034c02b00cf004c04880bd11fd012eaf18260806f1cc4377873123fa00dc227845d04b600dc025845d08be1cc4311974d2d8a1bd2025c03708ba18e4398862323fa113c32a825b04ea008408a8a20806f1cc401b91fd286a0e0c0538380806f00ac42187310c4600dca89820f0ae500de398862323fa59a437a402b806e01a43c08013005602f4398862304a202440258461018609d40338b1f0251019e0488381113a029a025c0690eea1da4009802b017a226439886230186010c13a942f0132019c04f844f0082119c0258568813f43ec0004099913225f434c80010d7e1ba4a2c81e12f1501a6009802b017a1cc4311825101221bd41f883f30d7e1af435d841303ee00dc3508817007b17540068c6a806f01e4015c0130e62188c04180c304ea00ac22e84e5006e1bd437b83f30fae146cb34885108220ddc92d96810cde0fb45564037805611743988623007a181c30786bf0dd200da01ec7810ed200ac27284610186192c13a80830e62188c1288013012253c456d803d07020fa458f806907da0b8cbb49619180e05ac726847b11f901a63c09675126a133c6c2403d81861cc4a78878108c2024420880a706ee0f8c05c87810eea1184061825f01061cc431182510026024401e96952cea03f448180cf04b21f842798206807b19bc28583ed05c603cc2a5803d0f2a049457f403d8a160584279809f15fd00ae061827501061cc431182510026024408097690056301c01e841102c500f6080947516120e041f48935163e0a3c267866d2d821d22015c6230e62004c04180c30c962c24ba681012ed200f43ba82510c0e1afc374851b017600ac1c0403d84a21bd41f883f30d760ed42088413241a2c62015c001005648343508aa48057078450040138e62004c015827904ea192c00586f70a8a150401e81c90fae1ebc04881bb00e201668368167069d00f600987310056002c37b85450c461bd435e95452c2e245413a8091007a256c0f88059076258b48f2403d8c461cc400596171222086c00986f70a8a551404881cb23c900ae00987311c221cc42e693448027004c061801300561cc4005841307c2086c31186f50dee0944048803d0a8e018444e806908ba00049dc866100e101a644e8098807b09d4398800b0c461bd4b2486bf2a8a1bdc87e89150122152c11a845b08c210fc4a98249007a49dc60c402b8c461cc4009800b0dea1afcaa286f7122a09441c08387017607c40f481f902ae2774015854b2c8e116c23081e7035d00ae398801300161bdc1c389152a8a188c1288381017607a437a86bf03e227740ab815b00565c5c35e80910a8e002c085965f051227bc03e91fc80271cc4311884300260e1c13a800b12b603b48ff40138e62002c37b86230e62004c32a800b0dea1afc13a8279043603c40e998b91102152c22d8069019903c6048806111fd004e10d87310c9618ec13483830026502cad494ab11a203b603098b8819b210c02484228043008451940c5825a3f62052c267100501e6273825a8037045c00d85fb022e1014594835d01fe006c0a38079025a57fa03cc055080a2ca403c837d0af203346164079880a2ca47ec80790af204d48a28cbc80f33f642028b29014a01e4a1280ec814b3f642028b29018a213c05280ed8af233ac1a88cbc818b0314271880102de03b2052c9b50d2a23d411b81831309006e07f84051652045c1ae87d500aa0294088858b16e201b400d807902b22eec07887f9112e58bc221913700ed006e062869509c601b400d4111814a03fc08b8147080a2ca42c58111028e04cc0a18be28223007402a806d019a3c1c0cc819c814b015408b80ff076e22641ae811107c6) (ReplayFast.packedGroup 6 0x17e05a80f3001a020c0f3805e8133005c0198083313e59ac0698071013216a4068809f8afe039a04cc00d14b21344aa882651a1e342c0768f5c80cf005c0388033010615fc05380e700c20f2a01ec01700e2007c006803307e603940968fdb006f386c47f402380c2386a00fc017001a1344038801f170a323c63c85830b521a942bc803d1955007e6438c9707aa32ca00bc033003e005c0a790f5002e053c0068ad1003e00cc230808309a2008c6528cd5161603ac1b6835717d632143889643006e314c34a818502de15fc04c8f5d076e20241ac824f016608c201bc0330106034c9c888e100ce37ca011c4d1004600da033c7bb01f900de00b800d029e00dc019808319422bec06585bb043260240a581c5226100de0068ad109a2008c6508c4b0b761a5428f402387aa289a00bc01f0066008c00b868321e9005e011801f001a00cc00b826521e9005e01184d1006e241cb66809f0b5216b400b40378046007c014c0330409008e00684d1004641640148363069a0f341938ae116c62c6c4e18e3500ce00da014c00d20b213441328c131a662ccc108835119ca00a42bc8f5d1a5203349ba87ac805334cc348869500523192011c02306c60f6c341800d09a216ec108857f2766476c07887970a3e338469593751a49008e00f800d010613440118b2f00ee16ec101872309e22cc2011c3db09a2289a00fc0bb001a0994019801f11ee44c400680bb003e04e4065802301660302066cd230afe2cca060c00d0272173c019846101065a548a8855a803f02ec06580c10b92007a065c00d04ca00cc1f988092209007e060800d017609944a184d10196624469284e50cca1a4c35589bd11b6084400f8b2c8197175401984610196156c059c00d01e65b8405a80b310fa210c30940cb8baa00340198df101965b848f240cb903e2e32060c00d017609940118033018216ec89840c1801a09942688d331666624410884e51a321a4c4e08f5d175600f43d640bb80460d2c00684d1120e330c23785a90b5a02ec06083cd1012093c668803d013103061a584d108de0304002813d00a903061a584d1120e16b42d48cc3042e008c4698016807b003401e4017801a134400b40bb801a13447448681002f563400b8d7b007b1c3ca2684f3033e52cc1f540238106003432186f70d9e0e041a58023001a1344661803d20321344661803d0b7600342c18b2f040601de27280fe807b16ec00684d10d4a2cc469883db0422080c3cb80d480470034268803d1a6a241c0118d7c80cf1a44014403d801a13442c18b33120e14b4011d3750199004e01a8438801b0874009841d001e11840099821004200cca5280231baa003417180f308ba139410e841d0106038c03b80f500ce00f462c8a61141206fc104406787c20724530806680ef5ff45ef84f5141100f600994a500221184c1080210066008c6ea800d05c603cc22e84e50e56087420e808301c603d401e88ab00ce17642ea850b28fa23e47d4867d0411019e2a9974911f22f8a01ec607191247142a981330921008e0099821043a020c07e87d50e562d6c22e969500ee529420e803308c2156c00797fc80270874041803d31361174009969501fa4dec01183832d261e842b680ce804708740418013007a626c07e937b08ba50d4067401380ce00f423080cb0046004c0d19344804700f422e8067019650d40798721043a00cc230899b022a02ec0118795066a030208ac03d1c4d032e1c181550f69019e01e845d1c22019c07981d9140250d427a838302621a7a033c03d08ba020cb4a8d8b2d261e845a3403d81060134328803c809b0084238403d88ba1394019846101065a4cc4081a32eb21e84026803d0ace019c06582730baa55140e4847d019d032e2a4854b01960b8c6c24067807a0134b49879f01065d640d184e508c2019c2a480cb0b3d019eb49803d009a1e7c0d198810066020c2e480672cea496c60c85a680cf139423082e30a9e55144e383f0807b013428596930f461e7c3d080832eb2068cc40845d0c96097c0198461007a51f427c8c0726b6019c2ca85390cea22dc098814f1b29033e01984611255019e019846101065e0c171967524b630644df403d81065d640d19881043a00cc23080672f060b8c07e80d10079019eb4987a30f3e1e840d19881043a00cc23080830baa0f840e488df2d2a03f42b680cf103e19d4033404dad261e840d184e50066118408a811714021bbc02684fd0b9e05b208bc1150c0e068c37b96930f421174272803308c21a7c50086ef009a13d427e814d0b9e11f4834411581065d6460396930f461e840d1988108ba192c50090c7009a50d42b684ff02ba09ec12e8dfb1cea0a2c7ea41119b4e23ac76b410388c216a403e40258d02009207fc693164d005e00b83d5138616fc2dd80e4802f2f4c00b87bf1ab103c602a855d000903b626887970d2a035462e403789a2085c0c2803715e900ae005810521ea0c9c0418f0521ce070c01540cd9af21bfa065d54521fa11f41d3916c818701c409680e4818335d48fe89650d0204ea053d1051fb624cc193409f96c615fc6b94099999a2c2a02fc02116a501763aa8f30804f2c248eb85368037020c3e4802104f5005e5e983d31a65003620b87d525760de40068027014e005c00d854f24ba017404c80c12c5a027a02ec7d52e8e)))) (q (q (ReplayFast.packedGroup 6 0x1747b94039802e039405487c7050200a200bc0af01ca02a404f40158122013c345800b024202f406b80150c4e229c0e88eb901bd005602780d70d16002c05e8121012203f43bc80150c424fe4344866701164fd400b80388117188434486672e6e04c200bc1eb002d005600a8121009e035c2a985491e96157c00080ef0c42032c9398835021e07cc04e407588c20002027c65314fd01160ef8196802b02cc03a8461020a00540708bc10116047402780450289013e04880ad009d005608280b308c2005404880f70172097c22e84650222004e7b48f651eee3dac76a861b02de014c00980351d9102e604880b881ef024405684568173119402740b3800203dc345800b017a2a14939896680333e4400c40979832156a02bc0bd00c2049c0e480212e9202442a980e700fa015c04b92090172194c39587330446191c326808109061d1c05940b98122049c05e81c900c20084ba4855301ce015c03e9209001606c40de81930252020405c84bf0fae002c0c9809107563a2442c412981220084ba4855301ce015c22e807d04be19443258245178604cc40f87d70755049e05e81b1039201840de80490042542c230845b0a9a000400d80ef024e04a492e404188c200042508e64801b00340204005800a5a5a099c00d22d904c60028570818f0014063412f800a59ca03cc00500f104a600681a6824b001440d40af800a02ba091c0050311045e00289c8822b001409740d7800a035a04ec00d013904460028610821f00346494103801a2fd2080c005169503fe0028ab081fb00141c540fb800a2ad207ac00510c903ce002886081e3001491640ef800a26da076c0050df503ae0028d9081c70014b6c40d5800a363a069c0052cf103460068798819f001453940cd800a5a32065c00d12f103160068432817b001405e40c1800a294205dc005150502d60028a74816700341c940b1800a2952053c0051555027e0028a9a8133001453b4093800a29ba042c005156d020e0028a9880ef0014273404d800a2aba01ec005151d00ce0028a9c8053001454b401b800a2af4000400d9132001604c801b0106013400d803d070e01dc00280832e9a006c01e837f12b2003401980911c3600a40428809014d021600d8091000a1f440428191121261543a1859913d502164c78e0880ef0014041974d003600f41bf89591612003401983e907e61d143e8819100520fdc34c973d01de27fa014c00d1c3600a40c68283044e34ea01ec005010608740be4033802200a426e80292d8e0214bfe401b800a020c006801b013200f467b965d08cd006e353801b0126116c03b80330036001464f403d813200341f686a70126493c01e4099843200cc041800502c5006e00d80938106001410e81a306a5006e00d86a71841009e0b780708037006c0fe808308ae006c3128005020200a407b97592e9a116c8fe856d286a1ea43d889a3004e0864b2e8de50ce9006e01990e9001a024c22b825f01060014ba6801b02c605ec72f902b2eb222a431d821d012a5b0c81084ed04a6565c22a87810eea0ad46c689d50ce63e8a046d62d0cda1d7203bc0fb0051019e34080e68083113c020405f81421d2c6f8404b86f20df40d2403d805200f40c68283018a34ea01ec02900960a0a015c0472ac100a60028000803f187c0878da4802b001400a4017a50a3082006c08302020016015801f000a0034268803d00e2005c23089070b0647f437785a90a9213cc0058b22801b00ac01e801f002e003401984d10fa2241c2d48028805700f400f8017001a00cc268800b00561f4439c85a913860edc0a98daa800b00f400f801700661184268890724d211bc2d488770f1a235c0028a530aa6492c44e4005803e134402a8331000900f600f8017001a134401e86ed00165e8402f8067120e11bc2de8055000a2e1c34086951a25019e02f8017007a002c376801f09a2019c1e6836313861efc2da8ac480cf017c00b803d00161bb40a3801f0066020c0338b8b15761a046f9406789a20f4c3df405f802e00f4376809f00e100f601e90cb003e00ac27280710b061a1469f403d8056007c268803d120e019c2de8bd10b062b2201ec02b09ca007c00b800d0066134448381030b7a019c01e83b70d460f0201ec21709aa2b0c2c18bbe8057007c00b800d00166294034967f102a0f4c034402980161ce200fc01f00e2003400f8b2f00ce2afc03b89c0803f003400f8c97001a007c0338b831942270434984e51931007e00b800b002e00ac3e8800d006600a42d487390afe007a014c4d1042200f4b6d88bf11ae1f2c014802b002e1ab434886951c3a063c3cc403d8052003402f8d2b00ce5be45d3803d035216c40bb8791102622b42c884e9246e3492033c00b002d017e019802b002e08042bf8054805700340159784807b003426896f9174e066c140402b8052084400684d10b065b240bf84e526ea345c7008d2d0d261a044864029801a00ac1c08ce32f0a00a4686402b802e0034041857f003e2d4c278401f801a1bb40058055000a2e9434a85aa802f005c00f800d055e29e200fc01f002e00343718017001a00cc230808301c600f487a90e91e0a094c01a861703260864015811101fa3d9444380d3054a1fdc85180b113de0234876403d803e005c019803d00ce0264011805f045a282c508867f0275) (q (ReplayFast.packedGroup 6 0x3fec352806902fe5b241ec939326ea3672014c6a506a2002c1a580cf25ce2e4cc2883e3025a0f6466d84e3023d009600a8007001615d41a592fb0052002c0178d3309c60004012812531210096017800b06964bec6728351005e0d2c97d8024805f002c1b18357190a0db401780010016194c0928fa88053002c04280290afe029a017c00b011500a6005808b001600a401e8001017602b42bc804d0e1e01dc05580fe8053002c10d891b0faa107494281090125008e00b889d01221ef200dc01711390066038801780a6006433b80432a2211843128001094a006c76a8f2f091a00c40b385351ee204342898f390c3201747b280211eee005c1fe8395070a097c38f931d1e99006e62a845b0092118400095110036015c0e48bef270e0fb401d8cb88037315423080012a22267c079401988c2010400084a5022e12847b9401786320142007c03328aa0392006c017001a001400a80070696142c00c800100ee12bc6ea801b20de424421c8883116a00a400780230aea113c2c184f5143a12ac0384029802a32c47d9906f11fe001c13283f32b36241c0c98a1d094e1d542e282ab0b0e37c403940238046003c2ba85771aee1a046a8400f86f20df40078486804719fc34180831a9a5b3c05f857903562b2200cc4d10116178400a80070cfe006c65880190da615d200dc0570046267a00cc01511fe31ac7d9804b07e6566c0e3801a801b01e40028015000e10f421f807509a2022c0068683018e15e4038401789b2001400a800717de39e4353857500de2b1a002c035001602f43a9850b000a011429c85430d4e1c7c00a800715a600bc00b802d030d005e817903d1a1240da002c00b017a005c0148035000a0edc00c8015000e04ac05e8fb3005a37c450e90db0932039401c80a909a203bcc3b8122802f005400580bd00c601ac00b806f8e4632c2035cf77061e3ce2031c015017a2b1a01ac015001602f40028a0917de018c3bd876f006a000407785ef1f6650acbba86e080c70054003800b017a01ac2a6403597de118400580bd0a9e00a604880070032002c031806b0a7a227401a8a1d00526352035c019001600d46638d2f095a00a607285b1015200a2031c0190a72282401ad2a724ba13d422781250069001600a878d000a23fa00cc5c7003200543c64019802a25343e9810b0032018c726810b1cf217ba031c0190b8e01ac031883326621d2a035c4d901221e32031c7430b8e018c2d2816b1b9a1f4c4a6406380324a1c00580f10b8e161c3a9850b2a1a02847ce8a1d010e63543a59595095202442798883040222d42e280a901d900662e380631412267ca86801880c701ac031905a80d7171c5048bef16be00640488337022e58ac71740638b8e10c42a94053802a001a028cbef012240f44cf8a0900a6444c7f48fb100863c440b38d69196205c40288e9a80a7267c5f7903d0122014c03181271eed018e155903c807f24cc7ed403581de0002003c00700863c3a00fc5ef2b91001e003801f007e18942309361000244c425181fb022e3dd2016c06111fe3ecc2f7810b16f6571c1bb83790e41001e037803f006a117488c80b500d643d4011806f222200d422e9119016a01ac87a903b04c64264031863b2cca220c4668021226a149c6ea825f007e3dd415391051f6608bc0f290e3005a5fb438f875331363a8400381b905865c4a003c3f107e60e8c208800680d7099c81d403580de444401a806b00fa142c21a8887105e40ec04090f504ce373c0528f59226a4414871862309e20942040c03f00460202030c061008e39e4a4991e4810301bc8888001007e3dd4074808121ea008481d9135053a0d5415390af213244140f28247013102067ba806f222200d403e850b086a221c417903b04ce373c14e80a51eb244d4857910521c6188c044825080fb01bc88880e70a4e44d4010802721e901be01f862526c244c423085e1000100fe01f903b00fa008441c91352222010c7878fe7003e02047ba805910ce221c407831900de02a4c2f4081807e40ec0218f0f1fce01f48888021226a368c1319099063237540b38da50c5e064c87194751b0101f681d80539fce00fc01091350632118407a8000807f010c7f38f0f21ea059403e803f08b6446201fcfe700863c3c87a81650062014c81d830d2912099c4e885e90bca3ab43209111100e1fb489687db29d2155401f407d80e2007e888903b00fa3f9c00f948d003e064c05e407d810244d405c80cb12c2046403e40cb808e038a05cc081226a2274a0d88fe8103444481d95d10a4e21fc44387db114220bc6e790f500463dd4828855b113a0a9c88281c7017244b4359845d22324184029855704ea1124275808110ad02e629c8110816b444401a80b5226a186c21b88870fea21fc3ed80530852110c0b395630a4e3f9c87a903b1b2a091c18a811b220a492c7d988b703ca418205ac053004243d40b784290c3e40ea022c0af008902ce03d81691cbd02ae227947c808b005405c4025994202d401284e1192d009683580451706032c64b8ca1020216ec012404581a202cc1db8ca10f9602d464b85bd015601140bc40d1816a02fc65240cb8016329205cc7d101a21e12059c0af002a1e3a057c0210d4d02b61b18906813b008422b408b81f6022a04dc1ad0135022e0ca803280bb05946f0404f9ec6) (ReplayFast.packedGroup 5 0x2c433f80c08027003c79c800d20de001c0088901110623340008ac70c2e3ecc0098cb10e46391c814950d00e612bc03c4013801e3ce4006906f000e0044480887f114200047d9801f283640a4635801329c640dcae5805f2065004e83780071e7212ac5638027069d0046006906f0a4e14842948cb1002231aa007c001001a41bc00382ab001e149c290852919623dcc008d41b20d9003e00382ab08ae097c5638fb320de0014007906d00221604011801b0ab6010c2a284bb0025004600382ab1da63d641878f63003e32c2007cf1902d251e2000c021001a41bc65885270002001c569834f2ba2220c4668011001e0aac7988f62801f004400790288023003456980051f6600b4acd88b700b239c2007c00d20de001c79c84ab19620004569834f000a005c3ce906d038e003a000cad3001a41bc84880070d06005c0108cb10a4e23b4443882f10fe2284083867f00aa3ecc1a7800120da153c3ce801480030014003800d20de0d3c29380552122185c7d981c70a7200b41f98b592bc60fc420984110096511c1c483a10052004412f8001055654a47b140019e7228ac80b845d00ca0002008caf100220e0c4c9832105b60b840899036805309d491587150486023a00bc021001a41bc6358521000e001400b85531d11005e006800718d632c48379091003614844768883119a00b400b82ab20521ad406d9548802f013c79c4015916e40a41558f62801b00542318017000e001403880590042376c6588c6b029e148c0068e88802b005c03880430cae4d745638007000a32c423180c90ca60d3c0b7872301f1002e5aa867f00a900160178029002a001400580bd00363ac2017c045005300a400a800b017a0362014c0050016045400580bd1eee0054003802f005201dc00580bd0b52005400285c708ba11844f18097189a0264b198cae805f051c017852b1e5d00be03380548053000400280f48047005c8284005802a00a40058023000a38dc00386810185008e014802f0046008481540238052008c017800b0626439c04880bd11fd008e014812b0016016c3bf813b00460aac18080bd1ec5008e00580bd00521e04095802f0016008cc0180e4805f0bdc184830d205a016c8144029801600bc01895e3028e5d740028545002a02bc2a3889d158e01c41b580291aad00c60178fd900623eec17a83071fae016c7ed403197de00be0058091005e001c010803107da3eec504807b053e16747e7959707361f4c0464031812241b2017c00b004200ba014c029002a001c340809e805f00140a34029816e028c014800b0696138c2bc802f284a61441f193bb145a340c9eb8bca805f))) (q (ReplayFast.packedGroup 3 0x254003800d002200dc030802b1cbe4bbc3ad800b01aa1452005c0050016348c1b88024802300340088003000e001403d899f002a4c4c03f85810016015433f80a7002640b481790370c2a23b200ac00323ca0354000400d80064794000801501aa003200ac001008e5382006c007000a003474440138006001c15490f91da6097c036801d1e0d00460018007220e0aa481e400d800601ec00390a905524d62001c00d0002000c276800f800e00140a7400d800a010c0008e790042027431186530cae006406688368007015c000c0050d1623fc0068007000a41bc7d98001158e003c79c8011002641b40b480030152) (q (ReplayFast.packedGroup 2 0x26001800123ca0254097800b0002000c8f28095000e0014010809d1cbe097c163850b001a01ec05980eb16c61a0433d800f205a25c4775902f263200241dc400f8006001c154975b21f1002e001800b001a267c007400d8002000c8f28095006e018404d813f036e040c22b80c501b9002e000800323ca) (ReplayFast.packedGroup 1 0x1434580010006479404a812f000600048f280d3008e01ec00380090d0601c401f81670915)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36576 : (runProg 6 (evenMask 217) (s36576,get4 s36576 0) p36576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h48 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7131,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4548,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5255 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6184 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3633,(R Z7282 u82 82),(R u100 Z180 100)⟩,⟨(R u22 Z1027 22),(R Z4824 u90 90),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1920 u102 102),(R (R Z5518 u90 90) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2769 22),Z6456,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z402 u88 88),Z3881,(R (R Z7516 u24 24) u88 88),(R Z402 u88 88)⟩,⟨Z1296,(R (R Z4972 u76 76) u90 90),Z1296,Z1296⟩,⟨Z2130,(R Z5690 u120 120),Z2130,Z2130⟩,⟨(R u63 Z3024 63),Z6791,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4204,Z7663,(R u79 Z646 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5103 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2258 44),(R Z5886 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3222,Z6965,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R Z7192 u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4652,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6264,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,Z7341,(R u65 Z239 65)⟩,⟨(R u22 Z1084 22),Z4877,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1938,(R (R Z5539 u90 90) u120 120),Z1938,Z1938⟩,⟨(R u127 Z2852 127),Z6544,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4024,(R (R Z7545 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z4999 u76 76) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2147 44),Z5736,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3083 44),Z6832,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z693,Z4341,Z7705,Z693⟩,⟨Z1481,(R Z5139 u102 102),Z1481,Z1481⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z6997,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R Z7216 u82 82),(R u1 Z45 1)⟩,⟨Z935,(R Z4734 u76 76),Z935,Z935⟩,⟨(R Z1763 u102 102),Z5306,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3762,Z7440,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R (R Z4912 u76 76) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2010,(R (R Z5569 u90 90) u120 120),Z2010,Z2010⟩,⟨(R u113 Z2947 113),Z6648,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z503,(R Z4072 u76 76),Z7576,Z503⟩,⟨Z1382,(R (R Z5028 u76 76) u102 102),Z1382,Z1382⟩,⟨Z2179,(R Z5796 u102 102),Z2179,Z2179⟩,⟨(R u127 Z3152 127),(R Z6907 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z713,(R (R Z4412 u90 90) u120 120),Z7746,Z713⟩,⟨(R u22 Z1505 22),Z5172,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2367,Z6076,Z2367,Z2367⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7042 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7247 u82 82),(R u65 Z127 65)⟩,⟨Z972,(R Z4770 u90 90),Z972,Z972⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5457,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u49 Z2719 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z3847,(R (R Z7497 u24 24) u88 88),Z349⟩,⟨Z1261,(R Z4936 u76 76),Z1261,Z1261⟩,⟨Z2046,(R Z5605 u120 120),Z2046,Z2046⟩,⟨Z2990,Z6735,Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),(R Z4116 u76 76),Z7616,(R Z562 u76 76)⟩,⟨Z1405,(R (R Z5054 u76 76) u120 120),Z1405,Z1405⟩,⟨Z2229,Z5821,Z2229,Z2229⟩,⟨Z3201,Z6942,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),Z4482,Z7839,(R u15 Z735 15)⟩,⟨Z1529,(R Z5227 u90 90),Z1529,Z1529⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6132,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3324,(R (R Z7088 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7144,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4604 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1628 u24 24),Z5261,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6196 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R (R Z7293 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1063,Z4831,Z1063,Z1063⟩,⟨Z1926,(R (R Z5523 u90 90) u102 102),Z1926,Z1926⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6470,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z406,(R Z3974 u76 76),(R (R Z7523 u24 24) u88 88),Z406⟩,⟨Z1300,(R (R Z4977 u76 76) u90 90),Z1300,Z1300⟩,⟨Z2135,(R Z5720 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4224,Z7677,(R u79 Z657 79)⟩,⟨Z1447,(R Z5109 u90 90),Z1447,Z1447⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨Z3226,Z6976,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5290,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3726,(R (R Z7402 u24 24) u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),(R Z4886 u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1942,(R (R Z5552 u90 90) u102 102),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u52 52),Z6568,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z455,(R Z4040 u120 120),(R (R Z7551 u24 24) u88 88),Z455⟩,⟨Z1362,(R Z5005 u76 76),Z1362,Z1362⟩,⟨(R u44 Z2151 44),Z5742,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3101,Z6846,Z3101,Z3101⟩⟩,⟨⟨Z697,(R Z4370 u90 90),Z7714,Z697⟩,⟨Z1491,Z5146,Z1491,Z1491⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R Z7220 u82 82),(R u65 Z68 65)⟩,⟨Z949,(R (R Z4742 u76 76) u102 102),Z949,Z949⟩,⟨(R Z1787 u36 36),(R Z5419 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2682 116),(R (R Z6364 u24 24) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3771,Z7466,(R u15 Z315 15)⟩,⟨Z1174,(R (R Z4918 u76 76) u120 120),Z1174,Z1174⟩,⟨Z2025,(R (R Z5574 u90 90) u120 120),Z2025,Z2025⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4080 u76 76),Z7584,(R (R Z509 u76 76) u90 90)⟩,⟨Z1393,(R Z5034 u76 76),Z1393,Z1393⟩,⟨(R Z2183 u108 108),(R Z5801 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6911 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z717,Z4426,Z7757,Z717⟩,⟨(R u22 Z1509 22),Z5178,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2381,Z6100,Z2381,Z2381⟩,⟨(R u63 Z3271 63),(R Z7052 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R Z7255 u82 82),Z139⟩,⟨(R Z991 u24 24),Z4778,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1871,Z5481,Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6408,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z366,Z3860,(R (R Z7502 u24 24) u88 88),Z366⟩,⟨(R Z1282 u90 90),(R (R Z4957 u76 76) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,(R Z5623 u102 102),Z2083,Z2083⟩,⟨Z2997,(R Z6749 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u44 Z581 44),Z4140,Z7629,(R u44 Z581 44)⟩,⟨Z1409,(R Z5059 u90 90),Z1409,Z1409⟩,⟨(R Z2237 u108 108),(R Z5840 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3210,(R (R Z6949 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),Z4508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5233 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),Z6144,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3335,(R (R Z7094 u24 24) u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7162,(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4618 u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1644,Z5266,Z1644,Z1644⟩,⟨(R u113 Z2539 113),(R Z6212 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R (R Z7310 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),(R Z4868 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1930,(R (R Z5529 u90 90) u120 120),Z1930,Z1930⟩,⟨Z2806,Z6492,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),(R Z3996 u90 90),(R (R Z7529 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1304,(R Z4983 u76 76),Z1304,Z1304⟩,⟨(R u44 Z2139 44),Z5725,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3051 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R Z4242 u120 120),Z7689,Z669⟩,⟨Z1465,(R Z5118 u102 102),Z1465,Z1465⟩,⟨(R Z2318 u47 47),Z5968,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3232 63),Z6983,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z37 1)⟩,⟨(R u22 Z877 22),Z4688,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1712,(R Z5295 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6312,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z269,Z3738,(R (R Z7410 u24 24) u88 88),Z269⟩,⟨(R (R u22 Z1098 22) u24 24),Z4897,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1978,(R (R Z5557 u90 90) u102 102),Z1978,Z1978⟩,⟨Z2912,Z6596,Z2912,Z2912⟩⟩,⟨⟨Z475,(R Z4052 u76 76),(R (R Z7562 u24 24) u88 88),Z475⟩,⟨Z1367,(R Z5010 u76 76),Z1367,Z1367⟩,⟨Z2155,(R Z5750 u120 120),Z2155,Z2155⟩,⟨(R u116 Z3112 116),Z6888,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z705,(R Z4392 u90 90),Z7728,Z705⟩,⟨Z1496,(R Z5159 u102 102),Z1496,Z1496⟩,⟨(R u48 Z2352 48),(R (R Z6046 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3257 127),Z7014,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R Z7227 u82 82),(R u1 Z91 1)⟩,⟨Z961,(R (R Z4748 u76 76) u120 120),Z961,Z961⟩,⟨(R u100 Z1799 100),(R Z5429 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R Z6372 u24 24) u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,Z7484,(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),(R Z4925 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2030,(R Z5580 u90 90),Z2030,Z2030⟩,⟨Z2977,(R Z6714 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),(R Z4095 u76 76),Z7591,(R u15 Z518 15)⟩,⟨Z1397,(R (R Z5039 u76 76) u120 120),Z1397,Z1397⟩,⟨Z2187,(R Z5806 u102 102),Z2187,Z2187⟩,⟨Z3175,Z6920,Z3175,Z3175⟩⟩,⟨⟨Z721,Z4444,Z7768,Z721⟩,⟨Z1513,(R Z5190 u120 120),Z1513,Z1513⟩,⟨(R (R Z2396 u102 102) u112 112),Z6112,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),Z7070,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3614,(R Z7264 u82 82),(R Z164 u36 36)⟩,⟨(R (R Z996 u24 24) u52 52),Z4806,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1894,Z5492,Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z6420,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,Z3873,(R (R Z7506 u24 24) u88 88),Z380⟩,⟨Z1287,(R (R Z4963 u76 76) u120 120),Z1287,Z1287⟩,⟨Z2108,(R Z5650 u120 120),Z2108,Z2108⟩,⟨Z3008,(R Z6754 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z586,Z4158,Z7641,Z586⟩,⟨Z1413,Z5066,Z1413,Z1413⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5850 u120 120),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3214,(R (R Z6953 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z747 79),Z4526,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5239,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2520 49),Z6162,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7177 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4638 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1655,(R Z5279 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2548 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R (R Z7318 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1075,(R (R Z4873 u102 102) u120 120),Z1075,Z1075⟩,⟨Z1934,(R Z5534 u90 90),Z1934,Z1934⟩,⟨(R u127 Z2846 127),Z6512,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4008,(R (R Z7537 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1308,(R Z4989 u76 76),Z1308,Z1308⟩,⟨Z2143,Z5731,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4252,Z7695,Z688⟩,⟨Z1471,Z5130,Z1471,Z1471⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨(R u63 Z3240 63),Z6992,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z922,(R Z4724 u120 120),Z922,Z922⟩,⟨(R Z1736 u36 36),(R Z5300 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6344,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3758,Z7426,(R Z295 u102 102)⟩,⟨Z1129,(R Z4904 u76 76),Z1129,Z1129⟩,⟨(R Z2002 u47 47),(R (R Z5563 u90 90) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u49 Z2932 49),Z6622,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z483,(R (R Z4066 u76 76) u90 90),Z7568,Z483⟩,⟨Z1375,(R (R Z5023 u76 76) u102 102),Z1375,Z1375⟩,⟨Z2169,(R Z5790 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,(R Z4399 u90 90),Z7739,Z709⟩,⟨Z1501,(R Z5164 u102 102),Z1501,Z1501⟩,⟨(R u48 Z2361 48),Z6056,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3261 127),Z7032,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7237 u82 82),(R u65 Z116 65)⟩,⟨Z966,(R Z4754 u90 90),Z966,Z966⟩,⟨(R u100 Z1845 100),Z5441,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2706 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R (R Z7492 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1248,(R Z4930 u76 76),Z1248,Z1248⟩,⟨(R u48 Z2039 48),Z5591,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z6721,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R Z4104 u76 76),Z7604,(R u79 Z551 79)⟩,⟨Z1401,(R Z5045 u76 76),Z1401,Z1401⟩,⟨(R u44 Z2192 44),(R (R Z5815 u102 102) u120 120),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3196,Z6937,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),Z4462,Z7806,(R u15 Z727 15)⟩,⟨(R u22 Z1517 22),(R Z5222 u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6120,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3317,(R (R Z7083 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3618,(R Z7274 u82 82),Z173⟩,⟨(R u116 Z1016 116),(R Z4818 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1913,(R Z5510 u90 90),Z1913,Z1913⟩,⟨(R u22 Z2757 22),Z6444,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z392,Z3877,(R (R Z7512 u24 24) u88 88),Z392⟩,⟨Z1292,(R (R Z4967 u76 76) u90 90),Z1292,Z1292⟩,⟨Z2115,Z5662,Z2115,Z2115⟩,⟨(R Z3015 u90 90),(R (R Z6765 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),Z4184,Z7646,(R u15 Z630 15)⟩,⟨Z1427,Z5071,Z1427,Z1427⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5862,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3218,Z6959,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z751 79),Z4536,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5245,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6172 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z7116,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z7133,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4552,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5256,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6186 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3637,(R Z7288 u82 82),(R u100 Z186 100)⟩,⟨(R u22 Z1031 22),(R Z4825 u90 90),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1922 u102 102),(R Z5519 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u22 Z2773 22),Z6460,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z403 u88 88),Z3882,(R (R Z7518 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1297,(R (R Z4973 u76 76) u90 90),Z1297,Z1297⟩,⟨Z2131,Z5696,Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4206,Z7665,(R u79 Z647 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5104 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5890,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3223,Z6971,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z7195 u82 82),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4656,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5285,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6268,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z244,Z3703,(R (R Z7399 u24 24) u88 88),Z244⟩,⟨(R u22 Z1085 22),(R Z4880 u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1939,(R Z5540 u90 90),Z1939,Z1939⟩,⟨(R Z2855 u120 120),Z6548,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4028,(R (R Z7546 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1343,(R Z5001 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2148 44),Z5737,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),Z6837,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z694,Z4348,Z7706,Z694⟩,⟨Z1482,Z5140,Z1482,Z1482⟩,⟨Z2344,Z6026,Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6999,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R Z7217 u82 82),(R u65 Z62 65)⟩,⟨Z940,(R (R Z4737 u76 76) u90 90),Z940,Z940⟩,⟨Z1765,(R Z5310 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3763,Z7451,Z300⟩,⟨Z1167,(R Z4913 u76 76),Z1167,Z1167⟩,⟨Z2013,(R Z5570 u90 90),Z2013,Z2013⟩,⟨(R u113 Z2952 113),Z6652,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4074 u76 76),Z7577,(R (R Z506 u76 76) u90 90)⟩,⟨Z1389,(R Z5029 u76 76),Z1389,Z1389⟩,⟨Z2180,(R Z5797 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3153 127),(R Z6908 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,(R Z4414 u90 90),Z7750,Z714⟩,⟨Z1506,Z5173,Z1506,Z1506⟩,⟨Z2368,Z6080,Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R Z7043 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R Z7249 u82 82),(R u65 Z128 65)⟩,⟨Z973,(R Z4775 u102 102),Z973,Z973⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5462,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2727 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z353,Z3848,(R (R Z7499 u24 24) u88 88),Z353⟩,⟨Z1273,(R (R Z4952 u76 76) u90 90),Z1273,Z1273⟩,⟨(R u48 Z2050 48),Z5606,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,Z6736,Z2991,Z2991⟩⟩,⟨⟨(R u44 Z574 44),(R Z4120 u76 76),Z7617,(R u44 Z574 44)⟩,⟨Z1406,(R (R Z5055 u76 76) u120 120),Z1406,Z1406⟩,⟨Z2230,Z5822,Z2230,Z2230⟩,⟨Z3203,(R (R Z6946 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z738 15),Z4492,Z7842,(R u15 Z738 15)⟩,⟨Z1530,(R Z5228 u90 90),Z1530,Z1530⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6134,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3325,(R (R Z7089 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7148,(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z4610 u102 102) u120 120),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1629,Z5262,Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R Z6200 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R (R Z7307 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1064,Z4836,Z1064,Z1064⟩,⟨Z1927,(R Z5524 u90 90),Z1927,Z1927⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6472,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u76 76),(R (R Z7524 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1301,(R (R Z4978 u76 76) u90 90),Z1301,Z1301⟩,⟨Z2136,(R (R Z5722 u102 102) u120 120),Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4226,Z7683,(R u79 Z658 79)⟩,⟨Z1452,(R (R Z5112 u90 90) u120 120),Z1452,Z1452⟩,⟨Z2303,Z5960,Z2303,Z2303⟩,⟨Z3227,Z6978,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4682 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5291,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z262,Z3729,(R (R Z7404 u24 24) u88 88),Z262⟩,⟨(R u22 Z1095 22),Z4888,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1943,(R (R Z5553 u90 90) u102 102),Z1943,Z1943⟩,⟨(R Z2883 u24 24),Z6572,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z459,Z4042,(R (R Z7553 u24 24) u88 88),Z459⟩,⟨Z1363,(R Z5006 u76 76),Z1363,Z1363⟩,⟨(R u44 Z2152 44),(R Z5744 u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u116 Z3106 116),Z6868,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z702,(R Z4372 u90 90),Z7716,Z702⟩,⟨Z1492,Z5147,Z1492,Z1492⟩,⟨(R u48 Z2349 48),(R Z6036 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3254 127),Z7009,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,(R Z7221 u82 82),(R u65 Z70 65)⟩,⟨Z950,(R Z4743 u76 76),Z950,Z950⟩,⟨(R Z1788 u36 36),(R Z5420 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R (R Z6366 u24 24) u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,Z7472,(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),(R Z4919 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2027,(R Z5575 u90 90),Z2027,Z2027⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4086 u76 76) u102 102),Z7587,(R Z510 u90 90)⟩,⟨Z1394,(R Z5035 u76 76),Z1394,Z1394⟩,⟨(R Z2184 u108 108),(R Z5802 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6913 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z718,Z4428,Z7758,Z718⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨Z2384,(R Z6104 u82 82),Z2384,Z2384⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7054 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3594,(R Z7256 u82 82),Z141⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4781 u120 120),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1873,Z5486,Z1873,Z1873⟩,⟨(R u113 Z2738 113),Z6410,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3861,(R (R Z7503 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1283 u90 90),(R Z4958 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2104,Z5632,Z2104,Z2104⟩,⟨Z3002,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u44 Z583 44),Z4148,Z7633,(R u44 Z583 44)⟩,⟨Z1410,Z5062,Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z5841,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,(R (R Z6950 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),(R Z4518 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5234 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6146,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3341,Z7095,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7168,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4620 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1645,Z5267,Z1645,Z1645⟩,⟨(R u113 Z2540 113),(R Z6228 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,(R (R Z7311 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),(R Z4869 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1931,(R Z5530 u90 90),Z1931,Z1931⟩,⟨(R u63 Z2814 63),Z6497,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4002,(R (R Z7530 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1305,(R Z4984 u76 76),Z1305,Z1305⟩,⟨(R u44 Z2140 44),Z5726,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3056 127),Z6806,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R Z4244 u120 120),Z7690,Z671⟩,⟨Z1468,Z5125,Z1468,Z1468⟩,⟨(R Z2319 u47 47),(R (R Z5974 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3234 63),Z6984,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z38 1)⟩,⟨(R u22 Z882 22),Z4692,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1733 u36 36),Z5296,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2610 49),Z6316,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3739,Z7423,Z275⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4901 u120 120),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1990,(R (R Z5558 u90 90) u102 102),Z1990,Z1990⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z478,(R Z4054 u76 76),(R (R Z7563 u24 24) u88 88),Z478⟩,⟨Z1369,(R Z5011 u76 76),Z1369,Z1369⟩,⟨Z2156,(R Z5751 u120 120),Z2156,Z2156⟩,⟨(R u116 Z3115 116),Z6892,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z706,(R Z4394 u90 90),Z7729,Z706⟩,⟨Z1497,(R Z5160 u102 102),Z1497,Z1497⟩,⟨Z2356,(R (R Z6048 u24 24) u88 88),Z2356,Z2356⟩,⟨(R u127 Z3258 127),Z7020,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R Z7229 u82 82),(R u1 Z92 1)⟩,⟨Z963,(R Z4749 u76 76),Z963,Z963⟩,⟨(R u100 Z1800 100),(R Z5430 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R Z6374 u24 24) u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3827,(R (R Z7489 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1181,(R Z4926 u76 76),Z1181,Z1181⟩,⟨(R u48 Z2032 48),(R (R Z5584 u90 90) u120 120),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,Z6716,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z524 15),(R Z4096 u76 76),Z7595,(R u15 Z524 15)⟩,⟨Z1398,(R Z5040 u76 76),Z1398,Z1398⟩,⟨(R Z2188 u108 108),(R Z5809 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3177,(R (R Z6932 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z722,Z4446,Z7774,Z722⟩,⟨(R u22 Z1514 22),(R Z5191 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2397 u112 112),(R (R Z6114 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3294 127),Z7073,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3615,(R Z7266 u82 82),(R Z165 u36 36)⟩,⟨Z1004,(R Z4813 u90 90),Z1004,Z1004⟩,⟨Z1896,Z5493,Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z6424,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z383,Z3874,(R (R Z7508 u24 24) u88 88),Z383⟩,⟨Z1289,(R Z4964 u76 76),Z1289,Z1289⟩,⟨Z2110,Z5655,Z2110,Z2110⟩,⟨Z3012,(R Z6757 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z618,Z4160,Z7642,Z618⟩,⟨Z1414,Z5067,Z1414,Z1414⟩,⟨(R u44 Z2245 44),(R Z5851 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3215,(R (R Z6955 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z748 79),Z4528,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5240,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6164,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7186 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R Z4640 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z5280 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7319 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1081 22),(R Z4874 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1935,(R Z5535 u90 90),Z1935,Z1935⟩,⟨(R u127 Z2847 127),Z6532,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u102 102),(R (R Z7539 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1309,(R Z4990 u76 76),Z1309,Z1309⟩,⟨Z2144,Z5732,Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6822,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,(R Z4314 u90 90),Z7697,Z689⟩,⟨Z1478,Z5131,Z1478,Z1478⟩,⟨Z2338,Z5984,Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z6993,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3515,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z925,(R Z4728 u120 120),Z925,Z925⟩,⟨Z1737,Z5301,Z1737,Z1737⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6350 u24 24) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3759,Z7428,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R (R Z4907 u76 76) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2004,(R Z5564 u90 90),Z2004,Z2004⟩,⟨(R u113 Z2940 113),Z6624,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z484,(R (R Z4067 u76 76) u90 90),Z7569,Z484⟩,⟨Z1376,(R (R Z5024 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2170,(R Z5791 u102 102),Z2170,Z2170⟩,⟨(R u63 Z3128 63),(R Z6904 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,(R Z4400 u90 90),Z7741,Z710⟩,⟨(R u22 Z1502 22),Z5165,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u48 Z2362 48),Z6058,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3263 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R Z7240 u82 82),(R u65 Z117 65)⟩,⟨Z967,(R Z4759 u102 102),Z967,Z967⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5447,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2707 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R (R Z7493 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1257,(R Z4931 u76 76),Z1257,Z1257⟩,⟨Z2040,Z5596,Z2040,Z2040⟩,⟨Z2986,Z6729,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4110 u76 76) u120 120),Z7606,(R u79 Z555 79)⟩,⟨Z1402,(R Z5046 u76 76),Z1402,Z1402⟩,⟨(R u44 Z2193 44),(R Z5816 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3197,Z6938,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4464,Z7813,(R u15 Z728 15)⟩,⟨(R u22 Z1518 22),(R Z5223 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6122,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z7084 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3619,(R Z7276 u82 82),(R u100 Z174 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4819 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1917,(R (R Z5512 u90 90) u102 102),Z1917,Z1917⟩,⟨(R u22 Z2766 22),Z6448,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z394,Z3878,(R (R Z7513 u24 24) u88 88),Z394⟩,⟨Z1293,(R (R Z4968 u76 76) u90 90),Z1293,Z1293⟩,⟨Z2116,(R Z5673 u102 102),Z2116,Z2116⟩,⟨(R Z3016 u90 90),Z6777,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4198 u90 90),Z7648,(R u15 Z631 15)⟩,⟨Z1429,Z5072,Z1429,Z1429⟩,⟨(R u44 Z2252 44),(R Z5867 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3219,Z6961,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z752 79),(R Z4542 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5246,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6176 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,Z7119,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3403,Z7135,(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4596 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1606,(R Z5259 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2533 113),(R Z6188 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3639,(R Z7289 u82 82),(R Z188 u76 76)⟩,⟨(R u22 Z1032 22),Z4827,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1923,(R Z5520 u90 90),Z1923,Z1923⟩,⟨(R (R Z2800 u102 102) u120 120),Z6464,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3883,(R (R Z7520 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1298,(R (R Z4974 u76 76) u90 90),Z1298,Z1298⟩,⟨Z2133,(R Z5717 u102 102),Z2133,Z2133⟩,⟨(R u63 Z3031 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4208,Z7671,(R u79 Z648 79)⟩,⟨(R Z1445 u76 76),(R (R Z5106 u90 90) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5902,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3224,Z6972,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7196 u82 82),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4668,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5286,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6272,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z247,Z3704,(R (R Z7400 u24 24) u88 88),Z247⟩,⟨(R u22 Z1086 22),Z4881,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1940,(R Z5541 u90 90),Z1940,Z1940⟩,⟨(R Z2880 u52 52),Z6564,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R (R Z7548 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z5003 u76 76) u102 102),Z1355,Z1355⟩,⟨(R u44 Z2149 44),(R Z5740 u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3093 u52 52),Z6838,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z695,(R Z4358 u120 120),Z7708,Z695⟩,⟨Z1483,Z5141,Z1483,Z1483⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7001,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R Z7218 u82 82),(R u65 Z63 65)⟩,⟨Z941,(R Z4738 u76 76),Z941,Z941⟩,⟨Z1783,(R Z5311 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z7459,(R u15 Z308 15)⟩,⟨Z1168,(R Z4914 u76 76),Z1168,Z1168⟩,⟨Z2015,(R Z5571 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6668,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4076 u76 76),Z7580,(R Z507 u76 76)⟩,⟨Z1390,(R Z5030 u76 76),Z1390,Z1390⟩,⟨Z2181,(R (R Z5799 u102 102) u120 120),Z2181,Z2181⟩,⟨(R u127 Z3154 127),(R Z6909 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,(R Z4416 u90 90),Z7752,Z715⟩,⟨Z1507,(R Z5175 u120 120),Z1507,Z1507⟩,⟨Z2373,Z6094,Z2373,Z2373⟩,⟨(R u63 Z3269 63),(R Z7044 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7251 u82 82),(R u65 Z129 65)⟩,⟨Z978,Z4776,Z978,Z978⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5463,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2731 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z354,Z3849,(R (R Z7500 u24 24) u88 88),Z354⟩,⟨Z1274,(R Z4953 u76 76),Z1274,Z1274⟩,⟨(R u100 Z2063 100),Z5607,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2992,Z6746,Z2992,Z2992⟩⟩,⟨⟨Z579,Z4124,Z7622,Z579⟩,⟨Z1407,(R Z5056 u76 76),Z1407,Z1407⟩,⟨Z2231,Z5826,Z2231,Z2231⟩,⟨Z3208,(R (R Z6947 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4502 u120 120),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1536,(R Z5229 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R (R Z7091 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7150,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R Z4612 u102 102) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1630 u24 24),Z5263,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6204 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3647,(R (R Z7308 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1065,Z4857,Z1065,Z1065⟩,⟨Z1928,(R Z5525 u90 90),Z1928,Z1928⟩,⟨(R (R Z2804 u86 86) u102 102),Z6488,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,(R (R Z7525 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1302,(R Z4980 u76 76),Z1302,Z1302⟩,⟨(R u44 Z2137 44),(R Z5723 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3049 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4230,Z7687,(R u79 Z659 79)⟩,⟨Z1456,(R Z5113 u90 90),Z1456,Z1456⟩,⟨Z2304,(R Z5962 u82 82),Z2304,Z2304⟩,⟨Z3228,Z6980,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R (R Z7204 u24 24) u82 82) u88 88),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5292,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6300,Z2594,Z2594⟩⟩,⟨⟨(R u22 Z263 22),Z3733,(R (R Z7407 u24 24) u88 88),(R u22 Z263 22)⟩,⟨(R u22 Z1096 22),Z4892,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1944,(R (R Z5554 u90 90) u102 102),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u52 52),Z6576,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z471,Z4044,(R (R Z7555 u24 24) u88 88),Z471⟩,⟨Z1364,(R Z5007 u76 76),Z1364,Z1364⟩,⟨Z2153,Z5745,Z2153,Z2153⟩,⟨(R u116 Z3108 116),(R Z6884 u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z703,(R (R Z4386 u90 90) u102 102),Z7717,Z703⟩,⟨Z1494,(R Z5157 u102 102),Z1494,Z1494⟩,⟨(R u48 Z2350 48),Z6042,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3255 127),Z7010,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3540,(R Z7223 u82 82),(R Z87 u82 82)⟩,⟨Z951,(R Z4744 u76 76),Z951,Z951⟩,⟨(R Z1789 u36 36),(R (R Z5422 u90 90) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z6368 u24 24) u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7477,(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R (R Z4923 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2028,(R Z5576 u90 90),Z2028,Z2028⟩,⟨Z2961,Z6712,Z2961,Z2961⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4088 u76 76) u102 102),Z7588,(R (R Z511 u76 76) u90 90)⟩,⟨Z1395,(R Z5036 u76 76),Z1395,Z1395⟩,⟨(R Z2185 u108 108),(R (R Z5804 u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z719,Z4438,Z7764,Z719⟩,⟨(R u22 Z1511 22),Z5185,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2393,Z6108,Z2393,Z2393⟩,⟨(R u63 Z3273 63),Z7057,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z158,Z3595,(R Z7257 u82 82),Z158⟩,⟨(R (R Z993 u24 24) u52 52),Z4782,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z1886,Z5488,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6412,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3866,(R (R Z7504 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1285 u90 90),(R Z4959 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2105,(R Z5635 u120 120),Z2105,Z2105⟩,⟨Z3003,(R Z6751 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u44 Z584 44),(R Z4154 u102 102),Z7635,(R u44 Z584 44)⟩,⟨Z1411,(R Z5064 u102 102),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z5842,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3212,(R (R Z6951 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z745 79),(R Z4520 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),Z5236,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6148,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z7096,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7169,(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4628,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1653 u88 88),(R Z5277 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R (R Z7313 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),(R Z4870 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1932,(R Z5531 u90 90),Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z6500,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z429,Z4004,(R (R Z7532 u24 24) u88 88),Z429⟩,⟨Z1306,(R Z4985 u76 76),Z1306,Z1306⟩,⟨Z2141,(R Z5729 u120 120),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z6816,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z676,Z4248,Z7691,Z676⟩,⟨Z1469,Z5127,Z1469,Z1469⟩,⟨Z2326,(R (R Z5976 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z6986,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z888,(R Z4698 u120 120),Z888,Z888⟩,⟨(R Z1734 u36 36),Z5297,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6320,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z284,Z3746,Z7424,Z284⟩,⟨(R u22 Z1101 22),(R Z4902 u120 120),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1998 u47 47),(R Z5559 u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u49 Z2921 49),Z6604,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z481,(R Z4056 u76 76),(R (R Z7566 u24 24) u88 88),Z481⟩,⟨Z1370,(R (R Z5021 u76 76) u102 102),Z1370,Z1370⟩,⟨Z2167,Z5752,Z2167,Z2167⟩,⟨(R Z3120 u108 108),Z6895,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z707,(R Z4396 u90 90),Z7732,Z707⟩,⟨Z1499,(R (R Z5162 u102 102) u120 120),Z1499,Z1499⟩,⟨(R u48 Z2359 48),Z6050,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3259 127),Z7025,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R Z7232 u82 82),(R u1 Z104 1)⟩,⟨Z964,(R Z4750 u76 76),Z964,Z964⟩,⟨Z1808,Z5432,Z1808,Z1808⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z6376 u24 24) u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R (R Z7490 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z4928 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2033,(R (R Z5585 u90 90) u120 120),Z2033,Z2033⟩,⟨Z2981,(R (R Z6717 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),Z7596,(R u15 Z531 15)⟩,⟨Z1399,(R Z5041 u76 76),Z1399,Z1399⟩,⟨Z2189,(R Z5810 u102 102),Z2189,Z2189⟩,⟨Z3194,Z6935,Z3194,Z3194⟩⟩,⟨⟨Z723,Z4448,Z7799,Z723⟩,⟨(R u22 Z1515 22),Z5215,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6116 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3297 127),Z7076,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3616,(R Z7268 u82 82),(R Z166 u36 36)⟩,⟨(R u116 Z1005 116),(R Z4815 u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1911,Z5497,Z1911,Z1911⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨Z386,Z3875,(R (R Z7510 u24 24) u88 88),Z386⟩,⟨Z1290,(R Z4965 u76 76),Z1290,Z1290⟩,⟨Z2112,Z5656,Z2112,Z2112⟩,⟨(R Z3013 u90 90),(R Z6762 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4168,Z7644,(R u15 Z621 15)⟩,⟨Z1418,Z5068,Z1418,Z1418⟩,⟨(R u44 Z2246 44),(R Z5860 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3216,(R (R Z6957 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z749 79),Z4530,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5241,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4644,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1657 u88 88),(R (R Z5282 u102 102) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2550 49),Z6248,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,Z7322,(R u65 Z237 65)⟩,⟨(R u22 Z1082 22),(R Z4875 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1936,(R Z5536 u90 90),Z1936,Z1936⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4018,(R (R Z7542 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1310,(R (R Z4993 u76 76) u102 102),Z1310,Z1310⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨Z3068,Z6827,Z3068,Z3068⟩⟩,⟨⟨Z690,Z4328,Z7699,Z690⟩,⟨Z1479,(R Z5135 u120 120),Z1479,Z1479⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6994,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z926,Z4732,Z926,Z926⟩,⟨(R u100 Z1752 100),Z5302,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2632 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3760,Z7430,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),(R Z4908 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2006,(R Z5566 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2943 113),Z6628,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z485,(R (R Z4068 u76 76) u90 90),Z7571,Z485⟩,⟨Z1377,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1377,Z1377⟩,⟨Z2171,(R (R Z5793 u102 102) u120 120),Z2171,Z2171⟩,⟨(R u63 Z3140 63),(R Z6905 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z711,(R Z4404 u90 90),Z7742,Z711⟩,⟨Z1503,(R Z5169 u120 120),Z1503,Z1503⟩,⟨(R u48 Z2363 48),Z6064,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3265 63),(R Z7040 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7241 u82 82),(R u65 Z118 65)⟩,⟨Z969,Z4761,Z969,Z969⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5455 u102 102),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u49 Z2712 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R (R Z7494 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1259,(R (R Z4934 u76 76) u120 120),Z1259,Z1259⟩,⟨(R u48 Z2044 48),(R Z5599 u102 102),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,(R Z6731 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4112 u76 76) u120 120),Z7610,(R u79 Z556 79)⟩,⟨Z1403,(R (R Z5048 u76 76) u120 120),Z1403,Z1403⟩,⟨(R u44 Z2198 44),Z5817,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3199,Z6939,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),Z4468,Z7828,(R u15 Z731 15)⟩,⟨Z1519,(R Z5224 u90 90),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6124,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R (R Z7085 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3620,(R Z7277 u82 82),(R u100 Z177 100)⟩,⟨Z1023,(R Z4820 u90 90),Z1023,Z1023⟩,⟨(R Z1918 u102 102),(R Z5514 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2767,Z6450,Z2767,Z2767⟩⟩,⟨⟨(R Z400 u88 88),Z3879,(R (R Z7514 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1294,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1294,Z1294⟩,⟨Z2121,(R Z5678 u102 102),Z2121,Z2121⟩,⟨(R Z3017 u90 90),(R (R Z6779 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4200 u90 90),Z7650,(R u15 Z634 15)⟩,⟨Z1438,(R Z5093 u102 102),Z1438,Z1438⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5868,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3220,Z6962,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z753 79),(R Z4544 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5251,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,Z7127,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7136,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4600 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1627 u24 24),Z5260,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6192 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z194,Z3641,(R Z7292 u82 82),Z194⟩,⟨Z1037,(R Z4829 u102 102),Z1037,Z1037⟩,⟨Z1925,(R Z5521 u90 90),Z1925,Z1925⟩,⟨(R (R Z2801 u86 86) u120 120),Z6468,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z405 u88 88),Z3885,(R (R Z7521 u24 24) u88 88),(R Z405 u88 88)⟩,⟨Z1299,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1299,Z1299⟩,⟨Z2134,(R Z5718 u102 102),Z2134,Z2134⟩,⟨(R u63 Z3036 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4220 u102 102),Z7672,(R u79 Z656 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5108 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2295,Z5922,Z2295,Z2295⟩,⟨Z3225,Z6973,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7198 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4672,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5289 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6292,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3706,(R (R Z7401 u24 24) u88 88),(R u22 Z259 22)⟩,⟨(R u22 Z1093 22),Z4883,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1941,(R (R Z5551 u90 90) u102 102),Z1941,Z1941⟩,⟨(R (R Z2881 u24 24) u52 52),Z6566,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4038 u120 120),(R (R Z7550 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1356,(R Z5004 u76 76),Z1356,Z1356⟩,⟨(R u44 Z2150 44),Z5741,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u116 Z3099 116),Z6841,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z696,Z4364,Z7710,Z696⟩,⟨Z1490,(R Z5145 u120 120),Z1490,Z1490⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z7007,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7219 u82 82),(R u65 Z66 65)⟩,⟨Z948,(R Z4740 u76 76),Z948,Z948⟩,⟨(R Z1786 u36 36),Z5312,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z6362 u24 24) u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7460,(R u15 Z309 15)⟩,⟨Z1171,(R Z4915 u76 76),Z1171,Z1171⟩,⟨Z2024,(R Z5572 u90 90),Z2024,Z2024⟩,⟨(R u113 Z2955 113),Z6669,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4078 u76 76),Z7581,(R (R Z508 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5033 u76 76) u120 120),Z1392,Z1392⟩,⟨Z2182,(R Z5800 u102 102),Z2182,Z2182⟩,⟨(R u127 Z3162 127),(R Z6910 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,(R Z4420 u90 90),Z7755,Z716⟩,⟨(R u22 Z1508 22),Z5177,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2380,Z6096,Z2380,Z2380⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7047 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z7253 u82 82),(R u65 Z130 65)⟩,⟨Z984,Z4777,Z984,Z984⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5474 u102 102),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2732 113),Z6404,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z360,Z3858,(R (R Z7501 u24 24) u88 88),Z360⟩,⟨Z1280,(R Z4955 u76 76),Z1280,Z1280⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z5622 u102 102) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z2994,Z6747,Z2994,Z2994⟩⟩,⟨⟨(R u44 Z580 44),(R Z4136 u90 90),Z7628,(R u44 Z580 44)⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨(R Z2236 u108 108),(R Z5835 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,(R (R Z6948 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4506,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1542,(R (R Z5232 u90 90) u120 120),Z1542,Z1542⟩,⟨(R u49 Z2510 49),Z6140,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R (R Z7093 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7159,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z4616 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1631 u24 24),(R Z5265 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6208 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,(R (R Z7309 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1069,Z4858,Z1069,Z1069⟩,⟨Z1929,(R Z5527 u90 90),Z1929,Z1929⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6490,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3982,(R (R Z7527 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1303,(R (R Z4982 u76 76) u102 102),Z1303,Z1303⟩,⟨(R u44 Z2138 44),(R Z5724 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3050 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4232,Z7688,(R u79 Z660 79)⟩,⟨Z1464,(R Z5114 u90 90),Z1464,Z1464⟩,⟨(R Z2317 u47 47),(R Z5964 u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3229,Z6982,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z36 1)⟩,⟨(R u22 Z875 22),Z4686,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5293,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),Z6302,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3735,(R (R Z7409 u24 24) u88 88),(R u22 Z267 22)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4893,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1977,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u52 52),Z6580,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z472,Z4048,(R (R Z7556 u24 24) u88 88),Z472⟩,⟨Z1366,(R (R Z5009 u76 76) u120 120),Z1366,Z1366⟩,⟨Z2154,Z5746,Z2154,Z2154⟩,⟨Z3110,(R (R Z6887 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z704,(R (R Z4388 u90 90) u102 102),Z7722,Z704⟩,⟨Z1495,(R Z5158 u102 102),Z1495,Z1495⟩,⟨(R u48 Z2351 48),Z6044,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3256 127),Z7012,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R Z7226 u82 82),Z88⟩,⟨Z960,(R Z4745 u76 76),Z960,Z960⟩,⟨(R u100 Z1796 100),(R Z5424 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2688 116),(R (R Z6370 u24 24) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7478,(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),(R Z4924 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2029,(R Z5579 u90 90),Z2029,Z2029⟩,⟨Z2965,Z6713,Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4092 u76 76),Z7589,Z512⟩,⟨Z1396,(R Z5037 u76 76),Z1396,Z1396⟩,⟨(R Z2186 u108 108),(R Z5805 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3166 127),Z6919,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z720,Z4442,Z7765,Z720⟩,⟨Z1512,Z5186,Z1512,Z1512⟩,⟨(R (R Z2395 u102 102) u112 112),Z6110,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7068 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3613,(R Z7259 u82 82),(R Z163 u36 36)⟩,⟨(R (R Z995 u24 24) u52 52),Z4783,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1893,(R Z5491 u120 120),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z6416,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3868,(R (R Z7505 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R Z1286 u90 90),(R Z4960 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2107,Z5636,Z2107,Z2107⟩,⟨Z3005,(R Z6752 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u44 Z585 44),(R Z4156 u102 102),Z7636,(R u44 Z585 44)⟩,⟨Z1412,Z5065,Z1412,Z1412⟩,⟨Z2241,Z5846,Z2241,Z2241⟩,⟨Z3213,(R (R Z6952 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1550 u86 86),(R Z5238 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),Z6154,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4630,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1654 u88 88),(R Z5278 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2547 49),Z6236,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R (R Z7316 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),(R Z4871 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,(R (R Z5533 u90 90) u102 102),Z1933,Z1933⟩,⟨(R u63 Z2826 63),Z6504,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,(R (R Z7535 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z4988 u76 76) u120 120),Z1307,Z1307⟩,⟨Z2142,Z5730,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6817,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z679,Z4250,Z7693,Z679⟩,⟨Z1470,(R Z5129 u102 102),Z1470,Z1470⟩,⟨Z2328,Z5980,Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z6988,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨(R Z1735 u36 36),Z5298,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6328,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,Z7425,(R Z294 u86 86)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4903,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2001 u47 47),(R Z5560 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2929 49),Z6608,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z482,(R Z4064 u76 76),Z7567,Z482⟩,⟨Z1371,(R (R Z5022 u76 76) u102 102),Z1371,Z1371⟩,⟨Z2168,(R Z5789 u102 102),Z2168,Z2168⟩,⟨Z3124,Z6897,Z3124,Z3124⟩⟩,⟨⟨Z708,(R Z4398 u90 90),Z7733,Z708⟩,⟨Z1500,(R Z5163 u102 102),Z1500,Z1500⟩,⟨(R u48 Z2360 48),Z6052,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3260 127),Z7026,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R Z7236 u82 82),(R u65 Z115 65)⟩,⟨Z965,Z4751,Z965,Z965⟩,⟨Z1817,Z5436,Z1817,Z1817⟩,⟨Z2700,(R (R Z6378 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R (R Z7491 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1236,(R Z4929 u76 76),Z1236,Z1236⟩,⟨(R u48 Z2038 48),(R Z5586 u90 90),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2983,Z6719,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z550 79),(R Z4100 u76 76),Z7597,(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5044 u76 76) u120 120),Z1400,Z1400⟩,⟨(R u44 Z2191 44),(R (R Z5814 u102 102) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,Z6936,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R Z4458 u120 120),Z7801,(R u15 Z726 15)⟩,⟨Z1516,(R Z5219 u120 120),Z1516,Z1516⟩,⟨(R Z2399 u102 102),Z6118,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7082 u24 24) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3617,(R Z7270 u82 82),(R Z167 u36 36)⟩,⟨(R u116 Z1006 116),(R (R Z4817 u90 90) u102 102),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1912,(R Z5509 u90 90),Z1912,Z1912⟩,⟨Z2753,Z6442,Z2753,Z2753⟩⟩,⟨⟨Z390,Z3876,(R (R Z7511 u24 24) u88 88),Z390⟩,⟨Z1291,(R (R Z4966 u76 76) u90 90),Z1291,Z1291⟩,⟨Z2113,(R Z5660 u120 120),Z2113,Z2113⟩,⟨(R Z3014 u90 90),(R Z6763 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4180 u120 120),Z7645,(R u15 Z622 15)⟩,⟨Z1425,(R Z5070 u120 120),Z1425,Z1425⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z5861 u120 120),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3217,(R (R Z6958 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z750 79),Z4532,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5244 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7191 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4646,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1659,(R Z5283 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z6256,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,Z7324,(R u65 Z238 65)⟩,⟨(R u22 Z1083 22),Z4876,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1937,(R Z5537 u90 90),Z1937,Z1937⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4020,(R (R Z7544 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1311,(R Z4995 u76 76),Z1311,Z1311⟩,⟨Z2146,(R Z5735 u120 120),Z2146,Z2146⟩,⟨Z3071,Z6828,Z3071,Z3071⟩⟩,⟨⟨Z692,(R Z4334 u102 102),Z7704,Z692⟩,⟨Z1480,Z5137,Z1480,Z1480⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6995,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R Z7215 u82 82),(R u1 Z44 1)⟩,⟨Z934,(R Z4733 u76 76),Z934,Z934⟩,⟨(R u100 Z1753 100),(R Z5304 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2633 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3761,Z7437,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),(R Z4910 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2007,(R Z5567 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2946 113),Z6632,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,(R Z4070 u76 76),Z7572,Z492⟩,⟨Z1381,(R (R Z5027 u76 76) u102 102),Z1381,Z1381⟩,⟨Z2172,(R Z5794 u102 102),Z2172,Z2172⟩,⟨(R u127 Z3151 127),(R Z6906 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z712,(R (R Z4410 u90 90) u120 120),Z7744,Z712⟩,⟨Z1504,Z5170,Z1504,Z1504⟩,⟨(R u48 Z2364 48),Z6068,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),(R Z7041 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R Z7244 u82 82),(R u65 Z126 65)⟩,⟨Z970,Z4766,Z970,Z970⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5456,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2717 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R (R Z7495 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1260,(R Z4935 u76 76),Z1260,Z1260⟩,⟨(R u48 Z2045 48),Z5601,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2989,(R (R Z6734 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),(R Z4114 u76 76),Z7611,(R u79 Z557 79)⟩,⟨Z1404,(R Z5050 u76 76),Z1404,Z1404⟩,⟨Z2203,(R Z5820 u120 120),Z2203,Z2203⟩,⟨Z3200,Z6940,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z4472,Z7832,(R u15 Z732 15)⟩,⟨(R u22 Z1520 22),(R (R Z5226 u90 90) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6128,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R (R Z7087 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z179,Z3632,(R Z7281 u82 82),Z179⟩,⟨(R u22 Z1025 22),(R (R Z4823 u90 90) u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1919 u102 102),(R Z5515 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u22 Z2768 22),Z6452,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z401,Z3880,(R (R Z7515 u24 24) u88 88),Z401⟩,⟨Z1295,(R (R Z4971 u76 76) u90 90),Z1295,Z1295⟩,⟨Z2122,Z5680,Z2122,Z2122⟩,⟨Z3018,Z6781,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4202,Z7651,(R u79 Z645 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5095,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z5872 u120 120),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3221,Z6963,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z754 79),Z4546,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5252,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36576 ok36576)
