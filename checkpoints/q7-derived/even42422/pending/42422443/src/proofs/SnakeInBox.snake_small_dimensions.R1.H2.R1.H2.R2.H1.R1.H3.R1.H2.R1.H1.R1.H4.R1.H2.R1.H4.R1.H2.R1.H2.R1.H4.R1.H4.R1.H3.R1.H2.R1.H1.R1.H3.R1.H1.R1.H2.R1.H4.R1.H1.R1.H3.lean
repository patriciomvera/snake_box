import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s34957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 7453223273088327909388) (lf 57349)) (node (lf 1368103) (lf 1008919577168183374) (lf 909830484191166524) (lf 1368103)) (node (lf 1695823) (lf 954858784151683116) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 1004411577950584844) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3440993) (lf 9002758786880050085908) (lf 11476770955)) (node (lf 26941055082509) (lf 9150368766067990708240) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 123156980039726) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 882795693293994020) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 1116999919636250640) (lf 6936804524210208047140) (lf 85771907383428)) (node (lf 3825655849) (lf 963865983540641816) (lf 3825655849) (lf 3825655849)) (node (lf 53332555816989) (lf 136354475212896) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 12818448432) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 878304193596047406) (lf 97861903990832) (lf 8117288054694580748428)) (node (lf 680003) (lf 8855274910680699322396) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 9298140911126400680014) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 1044942878508122180) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597579) (lf 3547567) (lf 891789696731316236) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1080981571400237142) (lf 1098986069003206724) (lf 8486322024707362447522)) (node (lf 7583965263) (lf 16912449580) (lf 7583965263) (lf 7583965263)) (node (lf 16846250155) (lf 1098955282677751820) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3441009) (lf 846758099175309332) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 7822347307946563190800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 8855364992568851546158) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 1044940127917113380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261025489527685140) (lf 136352529055768) (lf 8560172045895129923620) (lf 1261025489527685140)) (node (lf 16644513960) (lf 116553870278680) (lf 16644513960) (lf 16644513960)) (node (lf 8389369885) (lf 8855401025763917086774) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824769596) (lf 891817741525762098) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319067) (lf 13826023502) (lf 891820483057057840) (lf 1319067)) (node (lf 56630151028807) (lf 9298140883638609985564) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564517) (lf 9150566962934502342742) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1098987173548294214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 7453331359479384997900) (lf 11074117765)) (node (lf 11342766245) (lf 9663873040) (lf 9003002010946742485066) (lf 11342766245)) (node (lf 62127843385361) (lf 119852807815212) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 846758100181942292) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3219847) (lf 1098959680724140052) (lf 11745222791)) (node (lf 63225878470707) (lf 8855446040869469945872) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711868629) (lf 131953610063926) (lf 16711868629) (lf 16711868629)) (node (lf 16577880247) (lf 1004418176765280294) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 107213658357800) (lf 882796791798988838) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 1117015860944044056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763703452) (lf 1135020364117164104) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056891) (lf 101161445752888) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 927848737836482614) (lf 1098993765584617520) (lf 2214830097)) (node (lf 44535120453701) (lf 6715398561528040243240) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 105015977697340) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375389) (lf 122609640030288) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 7748542315054057996300) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 92368640737296) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605092909203) (lf 1117010363385823276) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194345) (lf 990873288258060308) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 878297594512916496) (lf 7231889378995314442276) (lf 10403094675)) (node (lf 65424633258023) (lf 100059182366744) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 116562057658446) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 990885382885965866) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386186389) (lf 116561319460908) (lf 1098971775351783466) (lf 103914386186389)) (node (lf 138551150198940) (lf 95667980976156) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 1135030259721961544) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056383) (lf 1044940129527726140) (lf 2056383) (lf 2056383))) (node (node (lf 417827) (lf 1080971125435793466) (lf 8560181064089500958776) (lf 417827)) (node (lf 981897982089117834) (lf 8264961092519480180776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642313) (lf 105012756086796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 1044956066809110620) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 6936723446222775697420) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1135020368882270286) (lf 1098981670956695612) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 1116988373152940076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425576) (lf 76972189941772) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 3539297) (lf 882786895388868628) (lf 11476885643)) (node (lf 1433647) (lf 123154966773776) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 7822239238048180518958) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 1004411579561197604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 1597464) (lf 8560118002699601379364) (lf 954848892909928580)) (node (lf 66524279136297) (lf 1135002771930857496) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 7822257256844736544822) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 115455096930352) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615890572) (lf 954870335063883822) (lf 909828284765110320) (lf 8117414157133615890572)) (node (lf 1728707) (lf 981870486714122268) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 9298239990318203011150) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 1098986069003329604) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1044912086343614476) (lf 1089541)) (node (lf 1384489) (lf 1080983768276009050) (lf 9003002007648207601732) (lf 1384489)) (node (lf 44535523123217) (lf 963870381587218476) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554573144292) (lf 1004392886789505044) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 85771571798148) (lf 3539313) (lf 7305793440084505690132) (lf 85771571798148)) (node (lf 3288719377) (lf 7896161305839299887120) (lf 3288719377) (lf 3288719377)) (node (lf 12618104422856248672278) (lf 8265096203806836424750) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498644) (lf 1099000915631702052) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261038684137005076) (lf 878297595318222876) (lf 1044925280483409956) (lf 1261038684137005076)) (node (lf 32439015923739) (lf 131948912115736) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 963872580610621498) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598973) (lf 97862910869554) (lf 16980598973) (lf 16980598973))) (node (node (lf 1826977) (lf 14631067738) (lf 990899676335603760) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 11274649640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 9150666042126304673878) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 122609103142986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 9002857861673805905932) (lf 13221798021)) (node (lf 15637749927) (lf 963849490866044944) (lf 1099005860212703312) (lf 15637749927)) (node (lf 50033618231379) (lf 138546787188780) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 891817739512496148) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398541) (lf 3441021) (lf 9003001981259928535060) (lf 44533509398541)) (node (lf 102816619585683) (lf 85766739034136) (lf 102816619585683) (lf 102816619585683)) (node (lf 15034138836) (lf 116560715481146) (lf 15034138836) (lf 15034138836)) (node (lf 9150697582724241866934) (lf 1099000915765919782) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 95668450738220) (lf 8560181054193896308774) (lf 33537051025429)) (node (lf 1548349) (lf 7822176177757792567324) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 1080980466318344264) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 990896933730746424) (lf 1007735) (lf 1007735))) (node (node (lf 270361) (lf 1008913531129298998) (lf 7453331383668640809016) (lf 270361)) (node (lf 1477224663142154308) (lf 8855220874082240544808) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15638257831) (lf 120959097626716) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 127550328922192) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92368641507460) (lf 3424599) (lf 990868890010124300) (lf 92368641507460)) (node (lf 837765199679471754) (lf 783705503087034384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206032956583854226) (lf 1135026961187029036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 1098983322371915796) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 8560054952304818077732) (lf 14161207443)) (node (lf 101717107957911) (lf 116553870049304) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 131955220676686) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114409) (lf 122607492284464) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730843) (lf 119859854393388) (lf 7305757423382114566186) (lf 121508719730843)) (node (lf 1564859) (lf 100066027552796) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 8265096221399022469198) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 1004411581708681284) (lf 1958111) (lf 1958111))) (node (node (lf 1466531) (lf 116559171977288) (lf 990893079265935416) (lf 1466531)) (node (lf 5436432453) (lf 1008898681950765096) (lf 5436432453) (lf 5436432453)) (node (lf 108807751488355205487820872) (lf 801717705861644300) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195179) (lf 1099005865245966440) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 6936741460621285212172) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1008922877850550356) (lf 9002902928456405270596) (lf 88859811120682653817520134)) (node (lf 131405532684431) (lf 589868) (lf 131405532684431) (lf 131405532684431)) (node (lf 7181262891) (lf 1004418175020449804) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3342691) (lf 1098959680723877908) (lf 24740957921293)) (node (lf 11142328842871013457934) (lf 8855256889685120040976) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832804037) (lf 7822257252446690033710) (lf 14832804037) (lf 14832804037)) (node (lf 13724936101522781798484) (lf 105014366961700) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838675991) (lf 13086818328) (lf 7453331372673524531236) (lf 5838675991)) (node (lf 8120639513) (lf 15033171992) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 963870381587365942) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 127556167467056) (lf 16846250171) (lf 16846250171))) (node (node (lf 778273) (lf 1116988373152940067) (lf 1098979471933243440) (lf 778273)) (node (lf 97926681115941660810297348) (lf 1134992876326420508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 8265123246295321624660) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281824) (lf 108858027147334) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 7231952416195958210572) (lf 2483200005)) (node (lf 31339370061863) (lf 1080987066810892384) (lf 1044943972181082182) (lf 31339370061863)) (node (lf 6510223433) (lf 102259413696556) (lf 6510223433) (lf 6510223433)) (node (lf 16913350884) (lf 860280997248581652) (lf 16913350884) (lf 16913350884))) (node (node (lf 3154239495) (lf 3342709) (lf 8117450179329202356244) (lf 3154239495)) (node (lf 3288702993) (lf 8043744265628499492880) (lf 3288702993) (lf 3288702993)) (node (lf 14430134423) (lf 9150666020136072118318) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 860290894061338662) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 107212853280796) (lf 882796790993518630) (lf 6107389979)) (node (lf 138001394393267) (lf 981897974504865816) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 8043744288718243676218) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050845) (lf 1098983324385181746) (lf 17249050845) (lf 17249050845))) (node (node (lf 1826971) (lf 16107462768) (lf 1044943972181000240) (lf 1826971)) (node (lf 127008023109831) (lf 927833887449907240) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876133) (lf 9150666047623862812768) (lf 1876133) (lf 1876133)) (node (lf 3293461) (lf 1004423676739420234) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 7748515293456293724172) (lf 4765048839)) (node (lf 15637881001) (lf 702640709660016656) (lf 15637881001) (lf 15637881001)) (node (lf 102158438020455122562727954) (lf 1117005965339246636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 1004413777510744084) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 3383707) (lf 6789149506826970382372) (lf 9731956877)) (node (lf 837769598262853778) (lf 11274616856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644833492) (lf 13825065032) (lf 16644833492) (lf 16644833492)) (node (lf 13872528070710259515448) (lf 860290894329774122) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237020685) (lf 100066497314860) (lf 9002956955159259398182) (lf 51129237020685)) (node (lf 68723570860061) (lf 819740897712635932) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 1008923970718318664) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899614) (lf 882810542942093372) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 794657) (lf 1135014320695902262) (lf 7453367412465659838520) (lf 794657)) (node (lf 6107553867) (lf 11274879016) (lf 6107553867) (lf 6107553867)) (node (lf 16577781927) (lf 666609717040283660) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 134155384815696) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11275468934) (lf 3391835) (lf 9003001976861882023948) (lf 11275468934)) (node (lf 8633913991695749628042) (lf 927820693310373904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1117024657037197356) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 1004393987374891044) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 927848735286345744) (lf 882795691481890852) (lf 1220629)) (node (lf 135801968418983) (lf 131948911886360) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 123159530176596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712016057) (lf 107764957872176) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914654638221) (lf 131954482479148) (lf 7305793452179133595690) (lf 103914654638221)) (node (lf 8657543217) (lf 116558702215196) (lf 8657543217) (lf 8657543217)) (node (lf 876647) (lf 8043744299713359953998) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 107758515519556) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274378863047984037892) (lf 123156241842248) (lf 7305793462074738245692) (lf 88255274378863047984037892)) (node (lf 5033730061) (lf 8855392010868080934952) (lf 5033730061) (lf 5033730061)) (node (lf 108807751488355205487591464) (lf 860290892316508172) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457325) (lf 7231790286609372577804) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 8560054939110678544396) (lf 1335431)) (node (lf 100616656707719) (lf 1135023667417153620) (lf 9002920942854914785348) (lf 100616656707719)) (node (lf 1071978770998018190) (lf 14630469676) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1925291) (lf 1044940126306500620) (lf 1925291) (lf 1925291))) (node (node (lf 80999653353768227677749252) (lf 3260777) (lf 9002839851673342902292) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 981863889644355600) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295802005) (lf 1116988373153153070) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576213) (lf 945846088077295652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 117660831105048) (lf 7453367401470543560740) (lf 12282159239)) (node (lf 136351858475176) (lf 1008906378532012056) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 7896134305132256542774) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 860290894866645042) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 188431) (lf 12483584058) (lf 103359462211632) (lf 188431)) (node (lf 1026937276495052932) (lf 8855364982673246896156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 9150666041026793046100) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 990900776048754758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 3162443) (lf 8117396131735627300876) (lf 1220741)) (node (lf 57727649128485) (lf 1135043458626453624) (lf 990902974870585418) (lf 57727649128485)) (node (lf 6510223377) (lf 1080966172666970156) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 860285395295158292) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3449251) (lf 8560181044298291658772) (lf 11745239183)) (node (lf 7583703057) (lf 9298122862643030704144) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164807) (lf 113261912113206) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 1004411579695415334) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 7305739406784581795878) (lf 14698127515)) (node (lf 102816351084699) (lf 1008922871206674456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520916) (lf 981897974504865864) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549821) (lf 1004410481391730744) (lf 16980549821) (lf 16980549821))) (node (node (lf 1826959) (lf 16912769148) (lf 115454224498736) (lf 1826959)) (node (lf 963883583311200390) (lf 1080956277062205480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 105014367084580) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 1098989367538212938) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1630343) (lf 3195219) (lf 891789697402585100) (lf 1630343)) (node (lf 32438613270539) (lf 7895909104260166680592) (lf 32438613270539) (lf 32438613270539)) (node (lf 118211795902611) (lf 1080980466318344236) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577312605488242360368) (lf 945860935041040404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 734172510832263184) (lf 8560036937906308562980) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1008898681950502936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961290) (lf 15033172040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130805) (lf 105014769614890) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736280076) (lf 10939334700) (lf 891806189405732906) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 981870486713892892) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695248) (lf 1080983764853276744) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 103360469008444) (lf 2105567) (lf 2105567))) (node (node (lf 123156108116112) (lf 981886984287633466) (lf 8560172056890246201400) (lf 123156108116112)) (node (lf 129207314800843) (lf 131952670539816) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 1004392886252634124) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 1044950569250971730) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885804043) (lf 3342685) (lf 7748371182666264117268) (lf 2885804043)) (node (lf 33538124898341) (lf 1116971880478507024) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 11677532206) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1004400584444756004) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 1008895936393117712) (lf 1044925280483147812) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 819750793317302296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 123159932829786) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 108858027065392) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572181645) (lf 11678277678) (lf 8560181056392919564330) (lf 121506572181645)) (node (lf 1441222253261226016) (lf 138548935098396) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1892581) (lf 9298122896727891165262) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 1004418178778546244) (lf 8658034801) (lf 8658034801))) (node (node (lf 125355601207458) (lf 136350381572168) (lf 8560172059089269456956) (lf 125355601207458)) (node (lf 6241787917) (lf 819750793317302316) (lf 6241787917) (lf 6241787917)) (node (lf 136904835915945) (lf 882782499154460684) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 6789140486433576091660) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 738667310071709708) (lf 155653)) (node (lf 30239724216359) (lf 1008919579315667022) (lf 8117477222917199183932) (lf 30239724216359)) (node (lf 44535523139655) (lf 981880382318559276) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465828) (lf 909832137485139980) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624254603) (lf 3473761) (lf 765693303735009300) (lf 13624254603)) (node (lf 33538393350157) (lf 100065222246416) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879364) (lf 131953073193006) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 1004410480049553444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 1135014318145765392) (lf 7231952429390097743908) (lf 954848892909928580)) (node (lf 3825655833) (lf 981880382318559256) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 138553498501216) (lf 6241869909) (lf 6241869909)) (node (lf 16980599027) (lf 6375997488) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 107214061240366) (lf 846777889042399280) (lf 8117414157133615939732)) (node (lf 1614019) (lf 927827290380369948) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 8855446074954330406990) (lf 1925351) (lf 1925351)) (node (lf 1056865) (lf 1044942872669577284) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335443) (lf 3178821) (lf 909804095509233676) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8117513256112264724548) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 100060390408236) (lf 5436465169) (lf 5436465169)) (node (lf 15772246187) (lf 1099000914021089292) (lf 15772246187) (lf 15772246187))) (node (node (lf 79174300680324) (lf 3457393) (lf 8117414150532183326740) (lf 79174300680324)) (node (lf 3288719405) (lf 7896134284241535614992) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 9150512897748741242926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 1044925280483532836) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330428900450345598996) (lf 89620667007004) (lf 891802891542118436) (lf 10330428900450345598996)) (node (lf 1531963) (lf 117653516124184) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 8855446061760190873654) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599029) (lf 909824987639660594) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319063) (lf 14228414548) (lf 909834881834975280) (lf 1319063)) (node (lf 43435608825863) (lf 8855446047466539712540) (lf 43435608825863) (lf 43435608825863)) (node (lf 6778560549) (lf 9298140915524447191126) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1098987168514957382) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 846753701128798220) (lf 13221601413)) (node (lf 128104447402149) (lf 819734300642705424) (lf 1044950569250865232) (lf 128104447402149)) (node (lf 62128917192721) (lf 123151745351724) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 882810540257738772) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3375485) (lf 8117513229723985657876) (lf 13892706439)) (node (lf 11289668611578869858322) (lf 9150666003643397701648) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711950551) (lf 136351656640566) (lf 16711950551) (lf 16711950551)) (node (lf 16577781975) (lf 1004423674323501094) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 7748515307749944885286) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 1117024657037197336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232471708) (lf 963886874261880904) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056887) (lf 122607895183416) (lf 1056887) (lf 1056887))) (node (node (lf 270365) (lf 954863187500105782) (lf 1098999263142838320) (lf 270365)) (node (lf 57729259987013) (lf 783718698971414568) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 107764958093380) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 120959097602128) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 8117477196528920117260) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 756683907067609104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 1135024762163740716) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17248952553) (lf 1004423673115541524) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 10939924496) (lf 7305676355290286866468) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 102258474057752) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003542139091) (lf 117661569302606) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 1044940128319766570) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 117658683621420) (lf 6936804527508742930474) (lf 121506572230805)) (node (lf 138551150198940) (lf 6715398554930970476572) (lf 138551150198940) (lf 138551150198940)) (node (lf 17248821469) (lf 1117024657037197384) (lf 17248821469) (lf 17248821469)) (node (lf 2023663) (lf 1098983325056270396) (lf 2023663) (lf 2023663))) (node (node (lf 1351843) (lf 1135014320964337722) (lf 909828285167910968) (lf 1351843)) (node (lf 1053955576127045770) (lf 9150404808059149271080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 76972189679628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 1044957723861254236) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 747674509326467084) (lf 1106053)) (node (lf 56628540203047) (lf 963886881576763476) (lf 9002956967253887303740) (lf 56628540203047)) (node (lf 131405532717255) (lf 1135002771930857516) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465768) (lf 122604942393356) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624369291) (lf 3162467) (lf 81369229557780) (lf 13624369291)) (node (lf 26941189349415) (lf 131951059927056) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916693) (lf 8264961095818015064110) (lf 14295916693) (lf 14295916693)) (node (lf 13724936103172250681444) (lf 909832139095752740) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 116558702747780) (lf 100066497314840) (lf 9002839860469435924516) (lf 116558702747780)) (node (lf 66524279136281) (lf 12214255640) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 8855274924974350483510) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 122609640030256) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 963877534318641198) (lf 101160438923312) (lf 270363)) (node (lf 1613893) (lf 1008892084880998428) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 8043744303011894837332) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 1099000917779185732) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1098955282677366796) (lf 1409392645)) (node (lf 26940786663461) (lf 1080983770423492698) (lf 9003056050843736145988) (lf 26940786663461)) (node (lf 62128917192783) (lf 1008906378532012076) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554573144292) (lf 860278798225293332) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3154255887) (lf 3178869) (lf 7453367392674450538516) (lf 3154255887)) (node (lf 7583703087) (lf 8855391997673941401616) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856248573974) (lf 8855392014166615818286) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980628) (lf 105014500917286) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 10940022812) (lf 8117513238520078680100) (lf 1269787)) (node (lf 11585104750433446215706) (lf 138546787188760) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053766869) (lf 1135009369000837178) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 945860937054306354) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269911) (lf 14631329882) (lf 1044942872669356080) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 819747494782402600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 9298239994716249522262) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 945866978798223434) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3490127) (lf 7305793435686459179020) (lf 1105927)) (node (lf 12416524453) (lf 981863889643962384) (lf 9003002015344788996178) (lf 12416524453)) (node (lf 102158438020456222141603906) (lf 954876376337989676) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 1004411578487455764) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035244966473436872716) (lf 3506557) (lf 9003056024455457079316) (lf 10035244966473436872716)) (node (lf 133603213631667) (lf 1008892084880637976) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354475983060) (lf 123157785346106) (lf 136354475983060) (lf 136354475983060)) (node (lf 2039929) (lf 105014769352746) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 107214061027372) (lf 909818389563260966) (lf 51129237069845)) (node (lf 4094124077) (lf 9297915703657241051164) (lf 4094124077) (lf 4094124077)) (node (lf 778327) (lf 1117009263874179144) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 1044940129259290680) (lf 1007711) (lf 1007711))) (node (node (lf 6509830169) (lf 1080971125167358006) (lf 846777890384609336) (lf 6509830169)) (node (lf 1477237857751474246) (lf 9150368779262130241576) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16040911047) (lf 127556167467103) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 127558314950736) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9664774276) (lf 3473751) (lf 1044912086343876620) (lf 9664774276)) (node (lf 1053944579064422562) (lf 9664036880) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 1080987063388209196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 1098959680724262932) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 89619861930000) (lf 801730896981262372) (lf 12013756563)) (node (lf 135802102669491) (lf 117653515894808) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 136353267253326) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114361) (lf 105015708942384) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521223348365) (lf 123156241842220) (lf 7453331375972059414570) (lf 88521223348365)) (node (lf 1564855) (lf 102265050841116) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 8855392031758801862734) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 909834889686761540) (lf 1958079) (lf 1958079))) (node (node (lf 1351717) (lf 117660831105096) (lf 1044936275599687736) (lf 1351717)) (node (lf 6241787979) (lf 1080956277062434856) (lf 6241787979) (lf 6241787979)) (node (lf 108807751488355205487820840) (lf 1004400582834143244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244331) (lf 1099005860212703327) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7231889365801174908940) (lf 1597573)) (node (lf 100617059377319) (lf 1080980471888609364) (lf 909834882237677636) (lf 100617059377319)) (node (lf 1071978770998051014) (lf 13825065004) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958123) (lf 990896930777956364) (lf 1958123) (lf 1958123))) (node (node (lf 1946296333) (lf 3424615) (lf 7231952420594004721684) (lf 1946296333)) (node (lf 11142328842871013425166) (lf 927820693310603280) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16443482325) (lf 954858784151896110) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250566740) (lf 90166329475108) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838921751) (lf 113262784528408) (lf 846766895268331556) (lf 5838921751)) (node (lf 66524279021593) (lf 16107044888) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 1008906378532159542) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 134153237332016) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 1116988373153112110) (lf 882808885621522480) (lf 221207)) (node (lf 125358554259650) (lf 7822347314543632957468) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990819) (lf 8855419056655101018196) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 122608834707526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7305739392490930634764) (lf 4630683653)) (node (lf 57727649128487) (lf 1080987068958376032) (lf 1098987168514834502) (lf 57727649128487)) (node (lf 7583965257) (lf 927843783054671916) (lf 7583965257) (lf 7583965257)) (node (lf 16913400036) (lf 1004396185324437524) (lf 16913400036) (lf 16913400036))) (node (node (lf 5301985295) (lf 3252619) (lf 8560172037099036901396) (lf 5301985295)) (node (lf 7583703085) (lf 8265105194513416765456) (lf 7583703085) (lf 7583703085)) (node (lf 16577650887) (lf 9298276001523035996206) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 882810541465698342) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 927848736091652124) (lf 91264834207782) (lf 10537361555)) (node (lf 103916399583387) (lf 1008919572671741976) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 9298239979323086733370) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050813) (lf 860290895269298232) (lf 17249050813) (lf 17249050813))) (node (node (lf 1237135) (lf 16107724912) (lf 111056043720752) (lf 1237135)) (node (lf 118211393151111) (lf 954855485616783400) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 1044946171204460618) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3244369) (lf 8117450174931155845132) (lf 1171591)) (node (lf 1044936279962468516) (lf 85771570872336) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020456222074355730) (lf 1135020364117164076) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129454063665) (lf 105013293219860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 3408255) (lf 6936723459416915230756) (lf 10805715085)) (node (lf 1089973376620322978) (lf 819747494782369816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 14227767368) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 882810541734133802) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569877) (lf 107214597963820) (lf 828755793683021866) (lf 51131384569877)) (node (lf 4094009373) (lf 85766739165212) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 1117010363385823304) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 882808887433527356) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 107214866546746) (lf 882806687403638840) (lf 10805813393)) (node (lf 7181393995) (lf 116559507521576) (lf 7181393995) (lf 7181393995)) (node (lf 15503777959) (lf 1004384090159480844) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 990907379560972370) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11275468932) (lf 3440987) (lf 738671705970737172) (lf 11275468932)) (node (lf 26941055131685) (lf 954842291477250064) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 1135043453861691436) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 860280998322323492) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 954852740864573456) (lf 891802890870849572) (lf 46731190542357)) (node (lf 135801968418967) (lf 136347495268376) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 131955623329876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 107758515421232) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682637) (lf 136350381572140) (lf 882798990822244394) (lf 121506840682637)) (node (lf 1441184869865881632) (lf 117658213859356) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 942183) (lf 8265105228598277226574) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 122608700489796) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348921001831055364) (lf 123158389325896) (lf 7453367414664683094076) (lf 10773348921001831055364)) (node (lf 6241738765) (lf 8855446054063609479208) (lf 6241738765) (lf 6241738765)) (node (lf 108807751488355205353373736) (lf 846753702135431180) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359023) (lf 666609716033650700) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 828739301008605196) (lf 1597575)) (node (lf 127005875314855) (lf 981902379597906006) (lf 945863679390908484) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 15033172012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 1044912086343999500) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 3342697) (lf 7231970434992514236436) (lf 86321394720907)) (node (lf 855780147877691534) (lf 1008885487811231760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 1135002771931070510) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 1004418176631062564) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 119859854393368) (lf 882795692287361060) (lf 14429642887)) (node (lf 16644513974) (lf 1080963973643681816) (lf 16644513974) (lf 16644513974)) (node (lf 8389369941) (lf 8855364996966898057270) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619420) (lf 882810542271004722) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 778263) (lf 1335368) (lf 990895278289027120) (lf 778263)) (node (lf 1026937276495052932) (lf 8855392004271011168284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 9298239993616737894484) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1004423676470984774) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3244363) (lf 8560117989505461846028) (lf 1351813)) (node (lf 57728185999397) (lf 702640708586242064) (lf 1044946171204337738) (lf 57728185999397)) (node (lf 7583965201) (lf 113254932742188) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 1004400583371014164) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3506553) (lf 909808493958610964) (lf 13892722831)) (node (lf 91882494582086001678942224) (lf 8265123208911926280208) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 116560447045686) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1004413778718703654) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 828753596270444582) (lf 12550627475)) (node (lf 138001260109995) (lf 981902372551442456) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197329564) (lf 1008919572671742024) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664395965) (lf 891817741928415288) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627507527822) (lf 16913031292) (lf 120952453726256) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 1116985074618040360) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 105014769737770) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 1099000918181838922) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 8560181039900245147660) (lf 11208351879)) (node (lf 58827831877675) (lf 9150287701274697891856) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605361361107) (lf 1117009263874179116) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323012656) (lf 945837291984273428) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 765702099828031524) (lf 5570207763)) (node (lf 1499191) (lf 1116985074618007576) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 16107044936) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554745) (lf 93464864358442) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663780156267462668) (lf 13086818348) (lf 909820588183650346) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 1008892084880769052) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600452128) (lf 1117012562409111624) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 945860937725395004) (lf 2105535) (lf 2105535))) (node (node (lf 303139) (lf 981891933633462330) (lf 9002893914660080746552) (lf 303139)) (node (lf 120410416439435) (lf 136350717116456) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500755017) (lf 1004393985764278284) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326245) (lf 1098993770618060882) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033517067) (lf 3318163) (lf 8117306064141126238228) (lf 5033517067)) (node (lf 24741897609229) (lf 95667175669776) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045637) (lf 113261375242286) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 860288694903832612) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046451145187332) (lf 1008913528579162128) (lf 1098968476816900132) (lf 10182981046451145187332)) (node (lf 9076653869361651826838) (lf 95662343831576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 136354072559706) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 111063492804656) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 13087653934) (lf 1044928579018293290) (lf 121508719730837)) (node (lf 565315) (lf 8855256896282189807644) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8265123242996786741326) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 990899682979577924) (lf 8658034785) (lf 8658034785))) (node (node (lf 1026913085091496068) (lf 136352529055816) (lf 9002893916859104002108) (lf 1026913085091496068)) (node (lf 6241689613) (lf 837765192095219756) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803301) (lf 1004410478438940684) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 6936714439023520940044) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 8560027917512914272268) (lf 155655)) (node (lf 30239321546759) (lf 1080977173353726030) (lf 990895278289190972) (lf 30239321546759)) (node (lf 61028331806791) (lf 1008901980485435436) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150666052579048063144) (lf 909804096918732812) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3490145) (lf 828743699055116308) (lf 11476787339)) (node (lf 33538124849165) (lf 9664266256) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832804051) (lf 136351119769646) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 891817740586237988) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747794) (lf 10939105304) (lf 7305739405685070168100) (lf 116558702747794)) (node (lf 8120639543) (lf 1080959575597105176) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 136355548954736) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 14965932080) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 927837191689322542) (lf 882806686598234160) (lf 8117414157133615939724)) (node (lf 1630403) (lf 954848888547246108) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 9298167932724164952142) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 1044957722250641476) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3195205) (lf 76971183046668) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1008926174237950042) (lf 8560235113882099269700) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 927841584031383596) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980517099) (lf 860277698713649172) (lf 16980517099) (lf 16980517099))) (node (node (lf 85771571798154) (lf 3482023) (lf 8560136008302017871892) (lf 85771571798154)) (node (lf 26941189365777) (lf 8265069165716397735952) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 9298086850338686091310) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 1098983323445657636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1261038683667218452) (lf 107212853051420) (lf 8560181053094384680996) (lf 1261038683667218452)) (node (lf 33539064487979) (lf 119852807815192) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890978005) (lf 9150666024534118629430) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245789) (lf 1004413779524010034) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 14228676692) (lf 107757508788272) (lf 1319055)) (node (lf 56630687899719) (lf 9298239962830412316700) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908965) (lf 8855446079352376918102) (lf 1908965) (lf 1908965)) (node (lf 3440913) (lf 1099000917913403462) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 7748479264659274694668) (lf 11074183301)) (node (lf 12416524455) (lf 79169669234704) (lf 1098993765584617552) (lf 12416524455)) (node (lf 101553901350691461298454544) (lf 131948912115756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943823) (lf 882786897200971796) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3391869) (lf 9002956945263654748180) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 85764859985944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711950549) (lf 138550679928886) (lf 16711950549) (lf 16711950549)) (node (lf 16577781943) (lf 1044940128051331110) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 11275624488) (lf 8560172046994641551398) (lf 1286173)) (node (lf 9224227824150619963546) (lf 756690502258327580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 981901273039798344) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 945860937456959544) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 954870335600754742) (lf 882803388868755506) (lf 6509830173)) (node (lf 57729796874311) (lf 7822203205952626606120) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 111063492976714) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 120952655151184) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11342585991) (lf 3359063) (lf 9002920912068589207564) (lf 11342585991)) (node (lf 102816082649227) (lf 7600815242275805528080) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 1008926169741606956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541480) (lf 1044940126843371540) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 13087408144) (lf 7453250307880231714852) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 4832198680) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003542139083) (lf 119860592590926) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 1098983323848310826) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186381) (lf 117660831105068) (lf 828755795293700138) (lf 103914386186381)) (node (lf 138551150198940) (lf 783712101901647900) (lf 138551150198940) (lf 138551150198940)) (node (lf 15101304993) (lf 7896161339924160348238) (lf 15101304993) (lf 15101304993)) (node (lf 2023647) (lf 891820491177246788) (lf 2023647) (lf 2023647))) (node (node (lf 1368227) (lf 113260637044808) (lf 8117477220718175928376) (lf 1368227)) (node (lf 1053962173196812426) (lf 837761894499958824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129453998121) (lf 122604942131212) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 1098999268176199772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 765688905688498188) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 981901280086278228) (lf 7453376426261984362564) (lf 88859811120685952419553314)) (node (lf 113813078204559) (lf 12214255660) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621449384) (lf 945860934504169484) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 3195235) (lf 945837291111579668) (lf 13624500363)) (node (lf 61026184060971) (lf 136349106503696) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206611) (lf 8855256906177794457646) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681428) (lf 909817291058266148) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1237015) (lf 107214597963800) (lf 7231970443788607258660) (lf 1237015)) (node (lf 3825541145) (lf 589848) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605853) (lf 927841584031531062) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 120959097602096) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 1008913530592428078) (lf 990893079265738800) (lf 270359)) (node (lf 5704851525) (lf 1080949679992668188) (lf 5704851525) (lf 5704851525)) (node (lf 1925315) (lf 8265105231896812109908) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 909835982755938374) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 801717704855011340) (lf 2483134469)) (node (lf 31338833174565) (lf 1117012567442522202) (lf 909835981749305414) (lf 31338833174565)) (node (lf 53331750412305) (lf 1116992771199516716) (lf 53331750412305) (lf 53331750412305)) (node (lf 16108044516) (lf 747678908379611156) (lf 16108044516) (lf 16108044516))) (node (node (lf 5301739535) (lf 3277173) (lf 882786896194338836) (lf 5301739535)) (node (lf 62125695688721) (lf 9150539902853831098384) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134471) (lf 8855446057362144362542) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982748884) (lf 860285396503117862) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959660571) (lf 13087506460) (lf 828753594659766310) (lf 3959660571)) (node (lf 103916399648939) (lf 954876376337989656) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 8043735281518988918842) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050869) (lf 990896933328093234) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269903) (lf 15033720928) (lf 1098986069003108400) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 837761893560320040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 8855446081551400173658) (lf 2007269) (lf 2007269)) (node (lf 3178773) (lf 1004418179181199434) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 7453367388276404027404) (lf 2617368583)) (node (lf 128105521160357) (lf 1008885487810838544) (lf 9003056058540317540434) (lf 128105521160357)) (node (lf 102157552558725185994768402) (lf 963883575726948396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 909832138022010900) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 3539325) (lf 6272640672762163413028) (lf 82209907429036952849072140)) (node (lf 133602945163411) (lf 92361929850904) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644751572) (lf 136351925076026) (lf 16644751572) (lf 16644751572)) (node (lf 66528306077753) (lf 860285396771553322) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537319477269) (lf 1335340) (lf 990883183661285414) (lf 33537319477269)) (node (lf 4094124061) (lf 783712100156801052) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 1135023662652096584) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1098983324787834936) (lf 974959) (lf 974959))) (node (node (lf 270353) (lf 1116992774085738550) (lf 9002857885863061717048) (lf 270353)) (node (lf 1477237857751474244) (lf 9297942731852075089960) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16040911015) (lf 134153237332063) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 134153237332048) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92368641507460) (lf 3539287) (lf 1098955282677628940) (lf 92368641507460)) (node (lf 1053937981793255562) (lf 819734300642869264) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1744981) (lf 1117015860944044076) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 1099000914557960212) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 107212047974416) (lf 828752495148138532) (lf 14161240211)) (node (lf 135802102669463) (lf 119852807585816) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 117661971955796) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018089) (lf 105015977410608) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914654638229) (lf 123158389325868) (lf 846770193803214890) (lf 103914654638229)) (node (lf 1564847) (lf 10469572636) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 9150539936938691559502) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 909834883244310596) (lf 1827007) (lf 1827007))) (node (node (lf 10773096719422698307588) (lf 119857706909768) (lf 1098979471933440056) (lf 10773096719422698307588)) (node (lf 5436432397) (lf 8265069178910537269288) (lf 5436432397) (lf 5436432397)) (node (lf 108807456308923179341512744) (lf 860288693293219852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 666609713886167052) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 7305676342096147333132) (lf 1138823)) (node (lf 96218610196615) (lf 1117009266760155220) (lf 7748542345840383574084) (lf 96218610196615)) (node (lf 999912930287337614) (lf 14227767340) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056427) (lf 990868890211549196) (lf 2056427) (lf 2056427))) (node (node (lf 3020038157) (lf 3178857) (lf 7453313349478921994260) (lf 3020038157)) (node (lf 96218744414351) (lf 954842291477479440) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 1008901980485648430) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028083) (lf 122606553006116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 116559171977240) (lf 8560136017098110894116) (lf 12282159251)) (node (lf 136901614297257) (lf 16643981336) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402717) (lf 1080963973643829302) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 134155384815664) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 1135014320159031342) (lf 891816085010481200) (lf 221199)) (node (lf 116561454579844) (lf 7896134290838605381660) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 9150566961834990714964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 945864779774967878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 7453313345080875483148) (lf 4630814725)) (node (lf 57728185999399) (lf 1135030262339436640) (lf 9003056051943247773766) (lf 57728185999399)) (node (lf 5436416017) (lf 954865381221548076) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 105013292957716) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3375481) (lf 9002893894868871446548) (lf 9731956875)) (node (lf 3288670225) (lf 8855401004873196158992) (lf 3288670225) (lf 3288670225)) (node (lf 14430036119) (lf 102266795671606) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 882796792805621798) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 954870333855924252) (lf 1044926379994775590) (lf 10537361547)) (node (lf 138001394393259) (lf 1080977167783411736) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 954876376337989704) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224522429) (lf 882810542673657912) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826967) (lf 16644333688) (lf 990902974870536240) (lf 1826967)) (node (lf 127007486173319) (lf 963862685005742120) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443547813) (lf 105012756471820) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 1044957722653294666) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1237127) (lf 3342673) (lf 8560172032700990390284) (lf 1237127)) (node (lf 1400875) (lf 702640711539064848) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 963886874261880876) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209296) (lf 81370236452884) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662170764) (lf 3441023) (lf 7231871364596804927524) (lf 87970662170764)) (node (lf 1089971177395601554) (lf 92363808899096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 14362001480) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 882798991828877354) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569869) (lf 102265520603180) (lf 846770192460939306) (lf 51131384569869)) (node (lf 8389107757) (lf 927827290380140572) (lf 8389107757) (lf 8389107757)) (node (lf 1827023) (lf 1135024762163740744) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 891817742196850748) (lf 2105591) (lf 2105591))) (node (node (lf 15100813469) (lf 927843788759089210) (lf 7748515317645549535288) (lf 15100813469)) (node (lf 58829979607051) (lf 117659019165736) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 860277698176778252) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 990907373118521426) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3490139) (lf 6936714443421567451156) (lf 1138699)) (node (lf 33538393350187) (lf 1008885487811002384) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158341) (lf 100067235512366) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 105014366699556) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046451145187346) (lf 954870333050617872) (lf 909817289648767012) (lf 10182981046451145187346)) (node (lf 135801968320663) (lf 138546786959384) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 136353669906516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 122608700391472) (lf 2056315) (lf 2056315))) (node (node (lf 121508719763613) (lf 138549404860460) (lf 8560172049193664806954) (lf 121508719763613)) (node (lf 1441222253529727008) (lf 123155772080156) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 942187) (lf 8855401038958056620110) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 945863686705791044) (lf 8658067553) (lf 8658067553))) (node (node (lf 10773348923200854310916) (lf 131952334995528) (lf 882808886426894396) (lf 10773348923200854310916)) (node (lf 6241787973) (lf 9150666016837537234984) (lf 6241787973) (lf 6241787973)) (node (lf 136905372803303) (lf 1004406080392364044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408175) (lf 6272631652368769122316) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 846753699786522636) (lf 1204363)) (node (lf 100617059360903) (lf 1008923975214694486) (lf 990899676335702084) (lf 100617059360903)) (node (lf 5436465225) (lf 16107044908) (lf 5436465225) (lf 5436465225)) (node (lf 16040943787) (lf 1044957718492545036) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3285391) (lf 7305757411287486660628) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 1080943082922901520) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 7822347324439237607470) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 990896932388569124) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 131954482479128) (lf 7748515306650433257508) (lf 14429905047)) (node (lf 136351858475176) (lf 1116992771199516696) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 9150512902146787754038) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 882803389875388466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778255) (lf 1597512) (lf 1044938474622779440) (lf 778255)) (node (lf 1630279) (lf 8043744272225569259548) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 8265123247394833252438) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1044943978019749958) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3260747) (lf 7231970430594467725324) (lf 1613957)) (node (lf 57728186064937) (lf 79167790186512) (lf 1098989367538090058) (lf 57728186064937)) (node (lf 62128917192777) (lf 116553870278700) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 860288693830090772) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3539321) (lf 990873288056635412) (lf 11745222795)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 119858981978166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 91265841102886) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1116999920441557020) (lf 8560118003799113007142) (lf 14698111123)) (node (lf 138001260044443) (lf 1080981565829988376) (lf 138001260044443) (lf 138001260044443)) (node (lf 9298167940976811344028) (lf 1080977167783411784) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980353213) (lf 891813887665029176) (lf 16980353213) (lf 16980353213))) (node (node (lf 1318945) (lf 878304194132918326) (lf 127550328799280) (lf 1318945)) (node (lf 1035945575395639430) (lf 1134999473395957800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 105015306608690) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 115461539381328) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 9002902897670079692812) (lf 13355835527)) (node (lf 32438747488267) (lf 756683905188560912) (lf 32438747488267) (lf 32438747488267)) (node (lf 133604958691475) (lf 981902372551442476) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991730552880) (lf 1004418175557320724) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 6789167521225479897124) (lf 5570453523)) (node (lf 31339772796967) (lf 95660598984728) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 16643981384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 945860936517435434) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736230924) (lf 113260637044780) (lf 93463857463338) (lf 85837127663781805736230924)) (node (lf 12685099164) (lf 1080949679992438812) (lf 12685099164) (lf 12685099164)) (node (lf 12987084341976450695200) (lf 1080987063388209224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 990896933999181884) (lf 2056439) (lf 2056439))) (node (node (lf 319523) (lf 1008908582051905594) (lf 891813886658396216) (lf 319523)) (node (lf 129206509461643) (lf 819747495990444072) (lf 129206509461643) (lf 129206509461643)) (node (lf 66527500754985) (lf 860280996711710732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162407) (lf 1098993765584724050) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3375457) (lf 7231871355800711905300) (lf 9597722763)) (node (lf 33538124898317) (lf 783705504831881232) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 116559910174766) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 860290893927120932) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 1080953530431176720) (lf 6789203550022498926628) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 927837185984806936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 138553095848026) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 111057050353712) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 878301994572759086) (lf 846774590507466800) (lf 121508719730829)) (node (lf 581699) (lf 837755297430192156) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 8855419053356566134862) (lf 1990885) (lf 1990885)) (node (lf 1056889) (lf 990899676537126980) (lf 1056889) (lf 1056889))) (node (node (lf 1026913085091496068) (lf 954876383787122766) (lf 891816085681651772) (lf 1026913085091496068)) (node (lf 1495245659191197708) (lf 95662343831596) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 132506789388457) (lf 891817738975625228) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195187) (lf 7231862344203410636812) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 747674507178983436) (lf 155659)) (node (lf 56628540153895) (lf 1117005970372755534) (lf 1044938474622943292) (lf 56628540153895)) (node (lf 100949364644900102929465358) (lf 1080959575597105196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110461608) (lf 1004413776973873164) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3514795) (lf 846758097833033748) (lf 13624270987)) (node (lf 11068316686594672508940) (lf 116557896908816) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14295916741) (lf 138550143057966) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867123) (lf 891802892548751396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 116558232961156) (lf 13086588952) (lf 828752496758816804) (lf 116558232961156)) (node (lf 31339772715033) (lf 1116988373152940056) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 138555109113976) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 115461539381296) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 927848737299611694) (lf 891813885987192880) (lf 8117414155484147122316)) (node (lf 1663171) (lf 963856087936204828) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 9150666037728258162766) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1098986074036666436) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 990868890009862156) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1008926176385433690) (lf 9002956971651933814852) (lf 8486322024707295297670)) (node (lf 62127843434569) (lf 954863182198259756) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980517093) (lf 738671709124853780) (lf 16980517093) (lf 16980517093))) (node (node (lf 85771370446980) (lf 3506545) (lf 9002857866071852417044) (lf 85771370446980)) (node (lf 3288719401) (lf 8855364976076177129488) (lf 3288719401) (lf 3288719401)) (node (lf 12617996332616565440534) (lf 8043735274921919152174) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135043461982863572) (lf 1098968476817285156) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1261038684137005078) (lf 783715955829489692) (lf 909817290051633188) (lf 1261038684137005078)) (node (lf 67624059232307) (lf 123151745351704) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218715) (lf 954865381221662778) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 105015306485810) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564833) (lf 14362894422) (lf 945863679390810160) (lf 1564833)) (node (lf 47833655336967) (lf 783718697226567720) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443580645) (lf 9298167937122211463254) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 111057050402890) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 8560136003903971360780) (lf 13221666949)) (node (lf 128105521160359) (lf 954842291477086224) (lf 1044956066809086032) (lf 128105521160359)) (node (lf 1728595) (lf 136347495497772) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1004410478975811604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 3416479) (lf 8560280123490093989908) (lf 1187857)) (node (lf 11289920815357025861650) (lf 10469212184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354475983060) (lf 12482838586) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577650871) (lf 1098983323579875366) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1080956280485314600) (lf 9002893904764476096550) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 92369446043676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1008922871206674504) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1004418177973239864) (lf 1056863) (lf 1056863))) (node (node (lf 2214797329) (lf 981891933365026870) (lf 7231970454783723536440) (lf 2214797329)) (node (lf 57729796874309) (lf 8264925063722461151272) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 115461539487826) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 122610311200848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342585989) (lf 3408215) (lf 945832893065330700) (lf 11342585989)) (node (lf 129205167055019) (lf 8855193839290336739344) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1117012562409111596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 1044916484390510612) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 765702101975515172) (lf 12013723795)) (node (lf 101717107957927) (lf 113254932512792) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 123159127523406) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 105015306240048) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 119857706909740) (lf 7231970447087142141994) (lf 121506572230797)) (node (lf 16912982172) (lf 7600842270470639566876) (lf 16912982172) (lf 16912982172)) (node (lf 17248821409) (lf 8043735292514105196622) (lf 17248821409) (lf 17248821409)) (node (lf 2023615) (lf 891820484734795844) (lf 2023615) (lf 2023615))) (node (node (lf 1400995) (lf 113262784528456) (lf 945857082321141816) (lf 1400995)) (node (lf 8634058124478159274122) (lf 927833887450136616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 860285394758287372) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 1098999263142862940) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 6789167508031340363788) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1008922875703066708) (lf 891820483728162884) (lf 88859811084653856798556166)) (node (lf 131405532717199) (lf 12482723884) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925227) (lf 945832893937762316) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3309923) (lf 990873288056373268) (lf 1155085)) (node (lf 61026049810471) (lf 819734301850910736) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 9150404811357684154414) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724918087124272316500) (lf 1004413778584485924) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691192343) (lf 10939334680) (lf 7305757420083579682852) (lf 3691192343)) (node (lf 8120639529) (lf 14227767320) (lf 8120639529) (lf 8120639529)) (node (lf 6510321749) (lf 954863182198407222) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 120952655151152) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 1080971124630487086) (lf 1044936275599491120) (lf 270351)) (node (lf 4899512325) (lf 1116978477548503068) (lf 4899512325) (lf 4899512325)) (node (lf 1925283) (lf 8855401042256591503444) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 1004413780866187334) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 6936804511016068513804) (lf 4630618117)) (node (lf 57727112241189) (lf 1135026965952036954) (lf 7748542346939895201862) (lf 57727112241189)) (node (lf 62127843434513) (lf 1135007169977434156) (lf 62127843434513) (lf 62127843434513)) (node (lf 16913400042) (lf 1004393986301149204) (lf 16913400042) (lf 16913400042))) (node (node (lf 3154239499) (lf 3309941) (lf 7748515297854340235284) (lf 3154239499)) (node (lf 3288703017) (lf 9298113855443775946768) (lf 3288703017) (lf 3288703017)) (node (lf 16577650899) (lf 9298167915131978907694) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 860288695038050342) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 846767993437683750) (lf 6107144219)) (node (lf 103916399648923) (lf 963883575726948376) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 8265096210403906191418) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 1044940128856637490) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564827) (lf 15033983072) (lf 108857020432432) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 92363808931880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 9150666044325327929434) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 990902975072010314) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 882782498147827724) (lf 2617434119)) (node (lf 15637749925) (lf 1080943082922508304) (lf 15637749925) (lf 15637749925)) (node (lf 102158438002440724053245970) (lf 1008919572671741996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 909808494965243924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389090458612408334) (lf 3359103) (lf 747687701318516772) (lf 10035389090458612408334)) (node (lf 133603213598867) (lf 783718697226534936) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644833494) (lf 138550948364346) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259515496) (lf 860288695306485802) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537050976269) (lf 1597484) (lf 1044926379995037734) (lf 33537050976269)) (node (lf 8389107771) (lf 10469343260) (lf 8389107771) (lf 8389107771)) (node (lf 1843423) (lf 981902372551442504) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 1099000916973879352) (lf 974943) (lf 974943))) (node (node (lf 6509830161) (lf 1116999922186387510) (lf 7305793459875714990136) (lf 6509830161)) (node (lf 1663051) (lf 100066832859176) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 860268902083624972) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 134148203995216) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11275387012) (lf 3359067) (lf 8117513225325939146764) (lf 11275387012)) (node (lf 1053944578863022218) (lf 79169669398544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 1135030259721961516) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 860278799299035172) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 927831143100301328) (lf 846766893926055972) (lf 14161436819)) (node (lf 100617327796375) (lf 123151745122328) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 119860995244116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018041) (lf 122608163455024) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682645) (lf 131952334995500) (lf 8560136020396645777450) (lf 121506840682645)) (node (lf 4094107697) (lf 113260167282716) (lf 4094107697) (lf 4094107697)) (node (lf 942181) (lf 9298113889528636407886) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 1004413780731969604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773348923201055662114) (lf 119859854393416) (lf 9002956965054864048184) (lf 10773348923201055662114)) (node (lf 6241738821) (lf 8855364989270316662824) (lf 6241738821) (lf 6241738821)) (node (lf 108807751456828358694338600) (lf 1004403881369075724) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375405) (lf 6936642381429482881036) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 765688907835981836) (lf 1204359)) (node (lf 127005338443943) (lf 1117009268907638868) (lf 8117477227315245695044) (lf 127005338443943)) (node (lf 1071978770998050958) (lf 14362001452) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1925323) (lf 1004423672578670604) (lf 1925323) (lf 1925323))) (node (node (lf 3020136461) (lf 3211625) (lf 7748461254658811691028) (lf 3020136461)) (node (lf 131403384971431) (lf 963849490866438160) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416773) (lf 1080959575597318190) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320661) (lf 945860936114782244) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 117658683621400) (lf 7305793448880598712356) (lf 14429642899)) (node (lf 12416630952) (lf 100060390408216) (lf 12416630952) (lf 12416630952)) (node (lf 6510321693) (lf 1116992771199664182) (lf 6510321693) (lf 6510321693)) (node (lf 68727731888189) (lf 860288695843356722) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 778267) (lf 13087719478) (lf 909830483788398640) (lf 778267)) (node (lf 125357547602052) (lf 8043708243428550230044) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 8855446078252865290324) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1004418178912763974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155205) (lf 3457353) (lf 828739302619283468) (lf 1155205)) (node (lf 31339370061861) (lf 1117024662070427760) (lf 945866977925791818) (lf 31339370061861)) (node (lf 7584096337) (lf 963872580610506796) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 122605479002132) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3424633) (lf 891794095449096212) (lf 9731956871)) (node (lf 7583703081) (lf 9150548910053085855760) (lf 7583703081) (lf 7583703081)) (node (lf 16577650839) (lf 12214403126) (lf 16577650839) (lf 16577650839)) (node (lf 16712130803) (lf 1004410480183771174) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 6936804525309719674918) (lf 12550643867)) (node (lf 138001394393243) (lf 981901273039798296) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 963883575726948424) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549853) (lf 882806688410271800) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564815) (lf 16644595832) (lf 1044946171204288560) (lf 1564815)) (node (lf 1035945575865442498) (lf 1008898681950535720) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15369543845) (lf 105013293342740) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 1098989372571549770) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1368199) (lf 3162451) (lf 9002893890470824935436) (lf 1368199)) (node (lf 32438747504683) (lf 7822122127965194256400) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092925651) (lf 981901273039798316) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323209264) (lf 122605479264276) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1204243) (lf 3506559) (lf 747687703466000420) (lf 1204243)) (node (lf 1089973376418857106) (lf 927833887449874456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 14630469704) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 909820589593149482) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 4832198691) (lf 882798990016774186) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 963856087935975452) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1008926169741606984) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 909830485197799484) (lf 2105583) (lf 2105583))) (node (node (lf 15100813457) (lf 927848738104918074) (lf 8117450199120411656248) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 123156577386536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 738667311078342668) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 1044950575089516626) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2885787659) (lf 3539291) (lf 7231862348601457147924) (lf 2885787659)) (node (lf 26941055131661) (lf 1080943082922672144) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 102266258800686) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 860285396368900132) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981044251920580612) (lf 963859940119330832) (lf 90165322580004) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 11677319192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 123159664394326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615731) (lf 108864469516336) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386137229) (lf 138551552344108) (lf 891806190077001770) (lf 103914386137229)) (node (lf 1441222253529661472) (lf 136349911810076) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 106994141370981130044981282) (lf 9150548944137946316878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056893) (lf 945863680263340100) (lf 1056893) (lf 1056893))) (node (node (lf 92370051022980) (lf 131954482479176) (lf 8117450201319434911804) (lf 92370051022980)) (node (lf 5436383245) (lf 11677319212) (lf 5436383245) (lf 5436383245)) (node (lf 132506789404841) (lf 882810539720867852) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506479) (lf 738667307924226060) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 882782497342357516) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1008923977362178134) (lf 1044942872669454404) (lf 6715398561535624495238)) (node (lf 6510223439) (lf 16643981356) (lf 6510223439) (lf 6510223439)) (node (lf 16846250187) (lf 1098983321835044876) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3375473) (lf 7453331363877431509012) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 1116971880478736400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 8043708253324154880046) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 990882084351082532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 963870385950048390) (lf 136350381572120) (lf 8117450188125295378468) (lf 963870385950048390)) (node (lf 136351858475176) (lf 113254932742168) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 8265096208204882935862) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227422780) (lf 1004410480989077554) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10551960966120767406094) (lf 13825761358) (lf 1098981670956531760) (lf 10551960966120767406094)) (node (lf 47834058006599) (lf 8855401011470265925660) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 8855419057754612645974) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1044943972181205062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 7305757406889440149516) (lf 10000375941)) (node (lf 101716168335525) (lf 783705503086870544) (lf 8117513259410799607882) (lf 101716168335525)) (node (lf 53331750363153) (lf 117653516124204) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 860290892853379092) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3187075) (lf 1044916484390387732) (lf 13892706443)) (node (lf 32439284424723) (lf 9150566924451595370512) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101255893) (lf 123157516910646) (lf 15101255893) (lf 15101255893)) (node (lf 16577880279) (lf 945860936248999974) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 92369915838504) (lf 846767994779959334) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1080987063388209176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 1117005965339246664) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345000124) (lf 105015709139000) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830105) (lf 107214598111286) (lf 134148203872304) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 95668786282536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 105015709261880) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 115455096930384) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 909804095912099852) (lf 11208417415)) (node (lf 58827831894059) (lf 6420223621556246741008) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 1008923970718318636) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161131920359472) (lf 990896931314827284) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10134659219) (lf 89619861700624) (lf 6936741473815424745508) (lf 10134659219)) (node (lf 30239992635415) (lf 360472) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 16912449608) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 990896932791222314) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 113262784528428) (lf 1044928579018031146) (lf 86322065875085)) (node (lf 16912982202) (lf 1116978477548273692) (lf 16912982202) (lf 16912982202)) (node (lf 106390194929471084095471648) (lf 1117015860944044104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 990895278490615868) (lf 2056431) (lf 2056431))) (node (node (lf 352291) (lf 1008913531397734458) (lf 7748524324844804292664) (lf 352291)) (node (lf 1053962173398212802) (lf 7600878305864728363048) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 57731273269289) (lf 765688908842614796) (lf 57731273269289) (lf 57731273269289)) (node (lf 3211559) (lf 1044956072647655516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3408225) (lf 7748380189865518874644) (lf 10403029131)) (node (lf 33538393350181) (lf 8855220860888101011472) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327672045589) (lf 117659421818926) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 882810541331480612) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 1080971122617221136) (lf 6936777502612443775012) (lf 117108525670533)) (node (lf 1515577) (lf 954858784151683096) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 131956428636256) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266907) (lf 122609103093808) (lf 8255266907) (lf 8255266907))) (node (node (lf 6936696433977169445004) (lf 837765199141748782) (lf 882803388063301680) (lf 6936696433977169445004)) (node (lf 614467) (lf 7600896313666168111132) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 9150566958536455831630) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 1004423676336767044) (lf 8657969249) (lf 8657969249))) (node (node (lf 125355399856260) (lf 963883583041880142) (lf 8560181066288524214332) (lf 125355399856260)) (node (lf 1495245659191148556) (lf 927837185984806956) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 136904835899561) (lf 891789698409218060) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227955) (lf 7305649320498383061004) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p34957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c25e42f986d60be216cc1e905b10b4e0f482d285af07a416b427183ce09c21ddc38507750ede1c283b687730e141dc43e3870e0f8a1f2c38707c911a61c4846889ef154427b44f38aa213ca278c55109e113d62a884f4a4c70e1c93145698a9e15a21dfc385077d4d7e2d892e8a65b0e24996531983ce4c620fec1e303f94b0e0f492c2a54f0dac953527f808649fa9aec5a70d494d6e3218664a5f3036416292f901f14d66091935791021ee645c87b8a6ab0394084535380660e42404c8b9101142063478391105222ba58ec0d9163941f683e9080a6a31254039534f8f6222ba2e8c5d10b921bca9a6c6250c4e16529a5c14102150efe03185d3077d450e06080bd004d0e461bd839097bb151c3c1855c962f423c8cd814f204d2b5658b8ad506062f7258bc30d162d41fe383852f0e7d119e1c48466a0fb41f483f8481228541f623c847520f94d261a98513223d4d1e1b680b925254d160e1834d025a055a9a1c47924454896240847924494d060a080b503754ce62d286088f9320843e4511f83a24ce288ec1310e02112426e50798e120d0283bd079223a41dc239911e8ac3151c2b0533f8b92182299ec63f0c7a1652905c881116f22e445b51518a8e0714289855c95a70c3c188830515a5451e864922908ee492a58ec37b006603dc983839088cf1a042334adb963a2b6a840d08122a211dc8a351fba14e482c23b91faa38346b484884772381119e0778466a6771e1c964932b0b294ce62a387830aba4b441bb4be3870e188c2ca434386d20d0a034c03b00ae01a23f6c8130fd92c76186830317c52b6e58e830115b54cde0728468a66b4cac99753338aa6153c265533185b2009c132813f06894cbe02b8224a65b15442a98462a65717442e6876e858b0784162512b87120394233507b8e120d0a83cd12b20f211bc83d512b88fa11dc89552c98f0e4b22994c38908cd2c5e1808b16a64f00e4037532585f604640375323870a171c1dd505da0ba4194201906ca643484490c840324414c7e0f285c904410d161b48344a63b0da43848344a63704dc0c253198c46023413742a186da0a820ffc1e30b6a07fa98bc59b0bdd4c5614e93138c96191c2ca521787f20fdc1f6921699874c4c181831119854c4e58a830516154c461b486730cee0d1a987c1e3261d20a643d882883fb16dc02481fc8f6321ec3d8431386261a3a987c04103fd4c362d687390d494c2e39d930989261a9a983c82b0f67204c3d9526b8ba649aa982c5a50b9207ea20bc54f0176105a981c639055a02ac14853018172035297fc77706e94bf62a3877f0886157a97dc7e70fa14be63fd87aca5ef07ec3c2876ea5eb0e142aa8553077d4bce03d82628ff722fc3fd52f18b2a1a5431452ef81de11aa976c5ab01514bae173926a859b009c93982cd05f14ba602080a8a5cf020c1f052e5827204d41f052e38aa6046c013813303754b8640a87f391a21fca3e1c8c70f8507ee38287030b2902a60f181fa814b029400680a88447079411152df81060f8a935c1e524d54b763858594a5b704bc26f52818aaa031494052d981060f9296bc70b08b613ca96ac5a50c2e18b2969c54703a24b3c2af92d1903a22164438884a59f07441bc52cd807e4a1401352cb86d21c44964c63d0edd4b1e2a883690e261dba1cbc047072d4b1634e873ea5871a0407782d4831319c42ca86b90d51061e0c381a103114b0624080d901f14afe2ce81f2875b16fc02883aca57b1c243b752bb82fa029a95cc86511a21ed295bc79510454ad639e862ea56708e413981f0a563051407c52af83b609e40fa52ad866606ea955c1712553034c04f47998f3222b434852a78d8e047417c52a58cc619843b752a388f2036c07c52a18b4207d294fc0f90f5f1f5c44e87aea53b1b5c371876ea53704443589299824e1b4c94bc7bd110e22ea94ac1a503460a843b182faa527190c1505291821e1acc17286d3100e234445a410b8e0e13ca082c5ab03f101ce085800f020901c6039800b00e14a3e36e928d8dda1dba945c0830c2e0f8c2aa84190eae1d7c330873f0c514a261c38623011a0f8a943c71106814a1607080df03754a0e0f185b103fd225e3fd88bf11551f7644b87dca503193420b429f86da0a7a933c5550c9a106a41cc1e924cd1f962aa84168f3f1e7c3f2482d917e20e23cac7951059225e45f88948fcf22fc3f3485d8f3221723cbc797112d20063cc8800905f1e5c417485b870612641ca483b870616dc1cb47fd907622cc42d47df8fbe23043fe527f870616a41cb429b86da0a6a3f4c7df11821fa293ec49907330e0c1cc527b917e1f7293cc383072d1fae45987eaa4ef078c0ff527581ca122c08447a7910618ce45287a68237045c08d80268c5f18cc2bd862ea4e7046408a8026a4e31c1c09c84f2a4df02ac15480cea4db1694332526b80c60892934c0e305a91ab60328067004d1a9e356857d0d4d499e071867705a949960d181ab0309479693291d707e24792932c3f307f64742931c13502720f92930c1a5035a061292fc2e7063507c60ed81f0a4bb07942c282cb044d496e3ad8753026e0d0a470c8e1131e0aa447f5259a4ae2a946ae843915392a962188435083a2a9292bc43324ab10dc2108d3a91c30aac15c88e0a4a7016c02f81ba8737010c1cd5251807e0422927c1d106e9) (ReplayFast.packedGroup 6 0x4e149f4c62f279b1e249b153859a0a4e4c1a48d010efe4f349f4835b183e0744159938f26fa206c27c88a309fa196c67d86350c6e18e43838139270a13d29f4cd071a02341428a81d106924df41598c1ea7cf073c9f2c56127c74d5c09353df85f6330a9c9c36727be4e4c68093dd8f12075c39e8568a793010c1ca5393a7662ddc0e293df183e17941a493dd1a0a1e0c28b93930abe0a8c4448c85103e02e494993c9249d4f7660f82b327b94f8614d82a10c8e09ba9efca8d277a307c54682b116ee307c5468091014a40923d2c1270f721e929eed39316ed4f6e0f993d98fb620aa9ebc38d07a2484a26fc70107a2137a9eac37527a71ef409353d1816610229e7c71309ed4f3621e8cdca797044c25553c98426330a9e3d003202e09cc81253c5855202ac9e053c3807e02829e0c377271603329dfc7c50f72048a38fc71f119b1f2446653bd886a33729ddc0d501764ee6675841d19b94ede0988701065517969db85e51a022f6c1a48c1f0f0607441579396a76f17949dacd01276710c466e53b18dfa1c7a9cfc10d03754de602b8222a5e31dd428a92f10abd17962f29379273e2f6a9d7c5c904454eb62d783928bcb17943c78cdd086a10745468ceb264b190405d866524da4c9420c53ab827213d29d4c637080d4e9e2e983bca74b04bc28693a38df6137a9c2d31919d63214062829e8bcb2f6c68282b706924e8c66e85e50cb222a440f9385271d4e8e68293a1886633729cfcb1506420c348c55365a6ca196a9cec1430e2613d29cdc0f302ad197e3df88768cb3197c3a28658a733070c9c75397a7064e5640e88850ac14e4e1a49391838a145c9be538f8f020dda9c6c0bb01a94e2e3d4881ca71333740e8878306ee207444284310ac14e1e05c829ea6c714d49b1538583922c529c1c78306ed4e060978158a6ff02e499a537d8f060ddc9bdd2d10abd4de65ed9377855e307a9bac5a70c114dce451865ca6e346a41fb9026a6df00dc9b6c083014d4dae31b839f08114da640f88a8a6cf075c2b45365914e15823dec7bd10394d8e0ea8568a6830f441cf922ca6770e7c1e548a7910a229a3d5c7ab019d4cd6321829ea663193414f42938c760a4a992c5c70c114c562d48392a60b217441352f387e2446a978c71f113b227443f52db913a1c7a964c81d110a2f723e6c05300aa06ea3cdc79b0f9918162d286048f571eac45452c58c821062960c59f21014afe320866483ef00ec0fb52b3a1e2167c87d52af88ea4222955c64305394a86077868105ad4a56005801702114a2e2d2928aa523079499d526f83d24cc2166c36b059944762d692f095b70dac9924ad386da4c5246bc1e526692356185929091a715449a048d18a924472467c7052591231e5698ada918b079498248c18c224bca45fc54925b522e60d39294916700c495048ad8b424aba452c1db257d221e01b92aa90f700cc96048758f0a4b12161c59d256507860f082c283db076c0f6426183be0982131c1df04c50f5e1bf83d690430734937455f8a8e157a1d4c37d075108460ee8210841b0774106420f83ba083a0f9c1db03e507be0ed81ee83eb076c0fa42c783c20b1a227c381089d0eae1be83aa875f0df41d7444b8702112a229c38108a511361c0844c89b7152426d44df8a92137a203c54d080d13662a484d88f9720843e5481f9042207a408c8211021202e410880a8f7f20843df47ab90421eaa431c88710c51f1e44387c69097221c4254813910e21d23d4c8870f511ef644387bc8013204c00447db90261f6a402c81310091e6e43d879a8f4321ec3d0485f90f6217a451c8a5114521264528848906f229441b47f1914a1fc22e0c8b90b8121a645c8868906b22e441a489d918e2312438c8c710e121064638840901b231c406488d91a222323cec8d10f3921be468886e90cb2344432484391a2210a403c8d1100d224e44e88ac90a722cc42947f991661fe2428c8c110a1222e45f888a8f2722fc3c94857917e215a3a8c8d30ea1224646b8750911f23543a8488d919e1d422e0c8930b8115de44685769117222c2bb47cf912215da3e6c88f0aed067e3e6819e8f971f3c0cf479d8f96067a004c79d00111e6e3cd80088f271e4c00444dd8a921372254c54b0951129e2a584a68957152c25544098a9a1022228c38108a115762a3855c8ab3151c2ac455b8a8e156a9a5c55126952f760e88bdca0f30da483c410b8aa2042a034c24100d14cbe0f2932e97c7079c5f1507b86d241ea99bc389266d4bae2e992eaa5fb073c97e52cf8f064b3a972c38725c94b9e1c392e6a5df1a0497752d9870e4b62082c1e302094b7e1c392de875b0df41d6439787060e5a96bc55125ad4a4e1b69292a6c3010c93c527d8b5249f2943c369250d49c6297927090b7011c42d429d86da0a720fbc1e303ed07e60f181f88837155420d426983ce09a2136c1e704d909ae0f3826a87370e1c1cd44ef8aa213ba1cac38307290e4e1c1839287cf0e1c1f343e1870e0f821efc38707bd49a60f49268882b155420a44138aaa104a20cc55508310bde1b582f685f70dac17d42fd86d60bf2231c38908c50d1e1b4834686830da41a0433f86d20cfa112c1e5044908860f28220844f0794113426f83ce09ba168c1e905a10b560f482d488d70e2423544658712119210fc1e5043d0ef61c283bc897b)) (q (ReplayFast.packedGroup 6 0x48e2a43c783039e10fc2b0548582221ac425454838a421c7e1a8871e90171584a3e880b11114b3604081e72599520621e8425173151fe2158b8ca8e70c2ca39547d8616043c35982e4a8f7047425e54798396049aa3bc6b10da151d60878111185151ce0879462a8e303b407481baa8df11542674ba18a2a145c27e8ba0a8db00f4037546b830a4c6c09a826ea8d300e408154678efe4542a32c00d002a01baa31c77b27cb072c9f2546180160054053545f86d204dc0dd545d8a5215a2a2dc137068951663a9870d0e2249b42ca544384da1914a2154578c9a031420c545584f639d2a29d0ef203a09ec8aa537782264dda9dbc34b04ae4edaa28c16d2509513e195944f06ed4e0e12b834b0e0204c49c1832b289f203440b544d8102512e30c826ca82b09b4042808101a91fc61ad94148fdf07449c1428784ae0d2c14387ef0fe21fcc40d82910e8a0ddaa24c41f087210c45495447886e107c6c34c1f826e41ea250c4a10d5118363808c1e8c17182c2bc860ca88b1e9c066419f833e03329ebd3d7027a0b42a1cc5ad0d4950a63af84f2a607193498153d7a5864f5c16954058c4209ba9f5c2ad0cb54efe9df815ca7af19fc27953d3807201aa9dec849110504ce09980fd03014ee607182d0913b157444e871ca76b11ac251421d8542085410e831ca767450c15053a187120e1c2785303818a0a8260fc2572606307c19553778d6a0b8a9abd28126320ff2998c01702013bbe9f588469a0f0444426c7cb109934163e381569a031d4c3ab84f5190b06b43f24c1f901a1fd238fc12d0dfa1c7c0ac48cd919a1c725edc12f09b92a360d684f4936f1e5c2bb474184260a7414d87630e8126d610982a10e8306cc17d43fd818a4cc21acc3fd06b22f6a1fed37707f90d669d08d0506b234043c79357151a0ff467a93d719090d669d9835887fb0d643a083fd136a4ed42f2c1d50bc926d69d08d0487fb1d041ac83fd136a341c9e693b4936b0d5460f43fda6ae2a341fe8741136e26d477780bb27713bbe7768eef03a6035404d809d02ce1f3401381bb022a0c6c6619182a7734ee41ac53bb811a09b288fc77719f74f4c1bc4ceba50a041a66ec3692809333601c87cd004d2dde44e855c8e830ff45bb94290e82333468081d70ad21e246838357277933363a08b7707fa145ca1c919a8e832ddca1c8b77285233349d08d05223e34049dd808f0a4e33ec09784f903860d64a18815919ba1d043e0841d10de33ac45f8641079e105a9ddc1d727760d6288fcb77287213e488f544186a650c2a1cc353183d4b6e3dc881906f1333627c942916ee070c68383570eee4b6c40e87c727423414a1c808f28624e14095812f199a510467d54438c461f92a20c55106d20d6466e8431083a340467581d70f1e02ec32081bb08324b1c03084b50b9e0ef2a1cd42919ba0d64218841d1a0233aca1ac1d727194e869d08358a8534d5c54653bd8a42466a9abd3bd06b145460e280f326ae45421acc3fd28520d649bb8bdb183e0a8c1598c851a0a02e49498213048a090466191cb04fe441a9bec1d126f90d66a14835903a60ff44db89b51e0a3c048cc8c1f06aa0d2c6838ccd026e1c241a1931d286a026c04e861904da02e40dd87cd01ce009aa1ac709026e0d0c0e9931b02fe14dc01c80e3020d0d66a1483fd16ee0d64a1c8c1f06a60a8c15782b3190a2f6c68280b90c861e1c94986650426091ca1a543f871a03cc8565439a872307aa1ec57b0b161aa2a1ccb7707fa0d4c8cc435996ee50a41fe8d072872307c04b8359208618bc15182af190a2f6c05c8643053e0204a1dc067014d50e61fe8357233150de01d9282a86b330c8e5543390e221faa18c37702b21f1c40e5429983e2a3415883fd23320d4c5bb834b199a04dc1aa8d07263a50a4a17c081285b00dc051542ba7b20e42a14cc1f05620254812542784920a72a12c21d0592009aa11c133026a1ab2a10c09b283f0274971541d826604d4013541b827606eaa0cc10f024d505e1a593f6833f18cc0cf484590e22112a0ac1372639504e2b09357a6ae04a2a08c77706aa4fda813d027203e0fbc81153f5a7ea0ddaa07c843080d503612b9154a8171afc3b7540987a2501e31d8406a80b1c341a1867b8cf61dbaa01c63b052150060229276a7ff17bc9fec7970fa54fee02c806aa7274e4c1fd83f323454e4e8d483f123694e16096834d02b14b6e1ab877706ed2c5609686fd06550ff69c9938525b6074c1fe93bb02fa4fec9d983fda7264b6c0e99385162a0ff49fdcd010bcb1e3c2b443fda7264b6c9c285e5183e0ff4683835b0f0e333467a8c850546095c8ae93f98c3209aa67ac64301724fc433243fd983e07443c18b1527264b6c0e983490e2a4bc428a835f0dea1bec8dd855f026e33ec151887f09ea321442083cf2602023c1fe4b15a7264b6c0e985e5069213e40be930101aa321403380b501762c540e48cf51a024df49ebc2a3183d33d66758cdd0a5214cc67d83e119ea0e549eb53898502405a9b1c1d10f06158296dca8d270a4e4c1a493890f1e07540e6856926c613e42948d0719f61ddc37d8c1f05624b6c1bb53f7839a0ac404a93c0a7eb1bec96dd2db102d4fce41b8882a7132a3468093890562307a9f8c24925254fbe10982fb03664a4a9f6c52d098d4e261a49388a7d721a42555385a726) (q (ReplayFast.packedGroup 6 0x4ca20f5c1eb06d60db47428249263d54b60bb80a6aa571ba4301552981b60da41b594e105b219dc7ed4ea18d961a3a742c1eb1d423a12a93ca6b2a4b0aa45fb552386d6330aa88c5830c613a86120821e9d0b531c7428ea10b3a166c73f4ea19f02168c7504e85a98e3a140f5550985522e9aa7bc5830c5152e62d686a30b1618a2a52d29702453e8632885ec9f3b12942664f658c2e4b7a7a5c5ad0e6e1a8a77bc4e108c53a1677b8f651e961bac77b8e7f29ee3a1475083c3297239ea5e7d4a5179d3d2e1b58cc31e953d96750836b1d4a548c1ac86cd1e970c6c73d4ef7a9ee1d6c3b38ef71e963e747d0951129ee0dac1ac86cd06363cea7a5cf652a12548c1b58cc306363d2aa91c75b0ece5446a8886f2aa3f0dac18b4b1d89022c72a84c36b2a12546c365951504520c5aa8ac0352a2a07caa8dc36b063554261e185bb0eb61d9c3798035043e08a40f987d30f2e17b432895091dd6194c79f550986b20db43668eaf1e253d963ad87671f023e1ca888f351eab1bcc790c6cd06b13bdea7b836b06da547c0188ef71eca3e042dd821f00ae54441148ef1044e3cd40f985830b0a1f4c3cb8f210e720dbc7a84f218b5a546a77bd51f29ee3c847ce80310b5a53dc1b5836d2a12087c02b951104523bdc1138f3b03e6160c2c287d30f2e3d54a8dc6290d4a194436585ea9e431a1479080d9006216b41b5836d2a360f0c10f80572a2208a478882271e9607cc2c287d90f62548c3b081af0d5611b4249848901f23f7c27985210a1633f2a8dd51b006216b41b5836d043e015c114822703e616143ec8829072211b423e86ab0e6e3f7aa90c7372611547e2d694f72a4a548472495112a3e3bdc79d8f558e720dbc7aa55258b5a3994a88951f1e223d2ca91c73906de3d82a90d5212a37546c1e180350b5a0dac1b681f30fb21f4c4148797072252d423686cb0d521614a8355219c86548439c8f512a223bc41b78f34aa4316b4a8fc36b06da015c113858509361aaaa8ec58b0d4954660058017020d5446122821e9e435444a7b8f311e423cbca8c951b8452087aa8cd51b006a54640f8551b86d253347668279295a3c62a8cc3c30b5a1f643e988290f2e0e44a5a846d0d961aa435386750e6e3cac2378f2caa2f4ff42f555158fa61e5ca5a5513a85607caa88c36906d60db416982d10b0a005c1134f2186d20dac790550f86d20dac7c38e6f1e353c867908e6f1f4154360408270aa171b2c354550986d60db42dc950780ae089aa82c7db1149540e1b4836d2a03188c0468270a9ff1b2c18d8f16a9fb1e4c3e881f2a9f716749ff88a494870c1452154c381b2530aa7cc85f0fb15126a248aa51a76108c54d54f786d60db4a7ac5d300c6089aa79c61725b153c600a80a0893b011c24e8394a9df50ac0fa43a98b760ea2a76c4e125b153ae25694e980b20ef2a73c1450e2a0d8aa72c4910729538e33a86a2a9c30da41b580ef0d020b62a6fc6170c5153762d494b0a4fb011c93e54c986d20db4a6454db809216dc1cc54d9860630b2a66c36906da4fe2184c66b01b20c2416288030ff61ec4455831381ee0c443474309860a0c0ca6643078cd6036418382c510061fec3d888ab062603da183c3070612533607b8ec7a69e1a3a758c17706b907ae763836903d60d7c7584e6f8cee0b4a0f5c1eb1cde3ac4a55d4b306d2069c0d7873d29993ac60f58e6f29660da40d381af1d6252ac0bf8b6b06962d3aa59c5b1261d52ae1b4834d06a6303a941c34d199d3b1e0f58e6f1d8b01149414ebf803a041a759c46d072538aea5981f283d707ac7158ead86d61bc418d4eab8b4e1aa2715c1eb29563ab4755822906d63b142ce94c71d6600d445287d711260c6c36586eb1d8e19ac347848108da11d47158ebf007252f2a6bc36b29ab1bac18d54d382f24942a68c7370d4d533e33a87370d5553360c0835ca9972dac1a78b78a993020413454c7807a53162d79278a98703dc3d788a4a9831b2c18d54bf8b660e4aa5ac3c30b764c5a895c4ad22553abe63c82ab19b507ae757836b198652d437481eaa97b039408341eb83d6094c75554bb8b66125c1c954b986d652de65b8303161952d61b58eaf19861d6c3b38ec70de652d471594b7005200d493e8eb2a96f3abc763836b19861d6c3b386f3296a38ac75594ab1d5a19ac2d086cb045207cc3eb88930d1e11b498a80391d66041c23a80e51d7d52d61b58cc31d5617fca558ead0cd616843658229006207cc3eb88930d1e11b424083931d6552ae755822906d20dac16992c3277219dc75f8e2b1d8e11e401885a103e61f5c44994ab0d960c6c6618eaea9671a3ca54c8930fad02a61b4836b05a60b442be800f01513aaea54836b06da2f3c7558c74a96300f493c54af8cd61a3aa56c73906bd52ae1b4836b05a6199c33b868f1d8d52a61b58317294a3abaa53c30117a55296180830315a1528e18b86f29d570a9c755421f86d60db402b821ea7d718e49f554a1900e20529e0c781039a0ae49e053d9a7b207c2a4fc5850776526aa4ec1e703ca0a72a4dc461097919fe22483d10a0648fa33dc67f0cf507b601881eca933024c0e08158a92f16cc9b054958f1e4d9aa49c6990d424c4aa48c6b10d9d501e0599406a91f050c38984f2913b1dd444e548d816a02dc013538ba7160de2a45c6c505f9522627e83d1083e) (ReplayFast.packedGroup 6 0xda41b68c3518020afc93ac25d04113b7630b85a50c621cf476e8e52917f168c45f42098b4600d41bd81dd04060824a7e4d0986d20dac1b68d091912095c6134ec78e723b1a6eac0dd1ba9097e0fa825f0fa13f6e1b4817d0e760d827ebc28b1e1937563378450917b013405488bd1ea237c401a85a31e3238fc7db87d106f65324768825f08ee11f42408f5b1eba37547b1425f83d607741b4836b06da32ec6648c7d0582097a7dbc1eb03e608ac77648bd809a069c0d788bd02fe3dac7db420b83d607741b4836d041608243e787930c1e01d41384fb786d23dd6607834d169d3dae13c94cd1bb922f605488bd01523c6c0f5836906da532476983252a6e31da766c27929923b3276ec3f51cbd3b1e2d68ea58c2e18c274ec1eb03e607d4115827929923b2a74bc28b1c6922f645e83691cef33241a58c14917b22f471c84811e6211dc795867508fa3cb4712c737190f16b435548bd917a321c23b848108fa53247728edd1dbe37562d694ce9a5b1bac3544cc78dd61a9a643d4c91c6122f61928369071a331a16cc81f117901361b4804d1cfa02a473b8dd5299239cc19281eb06da321c63b4079858e20143e7404d815239dc73f82d91cf637541b4804d1d623892026cdd51a5a01e44578e8b1d4a19ac0264e8b86d252b203cc3690f6201e4a568ea480f30da443d814506b901362cf83690d221c541b1817d1d3a0fd4748400983ba01e402680089a5b3a2c74b846d06d234b474e817d06c21cec75284811c4a03949284e8b88ea535c7524d2d88fa389401f8d2c96d30da41b58cb5069a2da2696c17724e90b6616c8dd498af1e7c415476d8b8e53aa189c20d0ae60b1216cce751cee07ac16e836b06da5324739828b18e902a616c80a90626375226ac03301f10c4ea70836906d60db416893b905a600742c5867704e239cc189835f1d2e39fc712847706d21db41b6835d02fa49c474e84a329e63a2c26a8d2d194e095c62b431386d2162c1b682711ce63a5c73f8e2508ee07ac73e8313190f0a2c73a431386d20db463e8c7709460d3c1a68c870a6e2d82054d50d29660c4c6f6824b01510f4e93d820e86270da418994ab06bd0c4e6f8836f1bc10b6615e82d90b461684a8742d987a654347ba8f6b05b2552c7ba950d07a63dac16c8dcf29c2383423b80db006a19a476381f306265502763c1eb1cdf08ac6f042d9a9c207ac73782d91fae3b1c1158f109d8f11dc06d8ec685b307ac7db86cb05b23f6c115953e9fb753847ed95289d8f00d4a9d42d9806a53841b4836b09023b1c0f987d90fae1ec4449868f0cce0b6406b92b12a453b1e240803503d608ac0528f07028a19a476392a29fb711dc3748fda9f6f53847db8477090255147ed4fb7806a53841b5951b1f6e54f40f987d90f62553c0a292a319863d12aa8c0150145553e1b4836b2a460b42a9ecfb72a5300d4a94953b83e61f643d880f9028a0292a91c00f003a02827dbcfb703d539be1b4836b1cca0b4c7378e3d0de215f42c28e3d04a21822737ce6f1c7e0dbc71a4e6fa9c20da41b58e6f1cb239a423a8e3503d60db4a6480a51c6205f41458273094630027b5cf75006a5434a7081eb2a7a08b47b58e592a8a39a423a866903e61f5c44995229ed707aca9e822d1eea00d4a70836906d607cc3eb88932a9255447b584772a753dae0f58035045a07cc3ec87d50ff220a47b58390aa53035ca944f6b83d608b4aa780c703d6162c33b8f6b1f9a3c4c7728433051609cc15d55518902553c33395238d1e1b2ca91554f86d20dac169554d8e7a18c2aa4c1b7034e0352a9ecf752a1a0f4ca9e9548aa97551470f5549aa9200d4a70836906d6552c7a295411cde3d32aa5c03529c255147568fd71fd25506aa081f2aa9339947568e3caa8f0dac378831eaa8b0da41b58e6eaa7f0da41b58e6f1e2554f60f5822b04520dac18b8eea9eeb54341e994e103d63dd472180312a7a54fcaa081f32a8708ac77855418cd211e406d87d10fb21f5c42b87b11126113c95180f70d1e1a440df8771253554fe33484790062036c0f5822d03e60c4e3ec87d70f62224c189553d857a543aa86c36906d64ee212fc20b04be222a7dec1f31f6f08ac1168eea95f30c141888af89ed70da41b6950c87a70da41b593b907a53b6623a868e8cbf1b3434743d39ed653841b4836b07a6396432f84751cde39a232fc03506d20dac1b682d105a600742c582711c62197c1c8882b0fb60b0c71a48bf806a07ac11788a50fb220a41c8865f878e394a1e9cf6b006a0dec0f585bd045e53840ee88a50fa21f643eb87b11052224c76c848107220f1c7de885701b619a495180f71116113c228868f0d2206fc08883d30df6142c45f86cd0cbe049a76cc36906d63b647378e1e9db300d40f5822f114a1f644148fb71db20da41b5836d010209c42c582d29db3538476e847707220f1c76c4fb7806a07ac11788a529c20da41b58fb72a7739bc7ed4fb783d616f41b4836b01b611dc16986670cee0dec0f581dd0fa2215c44584510c22134ca798fb69ed753847ba83811bee07ac2de822f057a07741b4836b06da0b449dc82d32a1e035c00e8e430cce162c018847904e2229476987d110ae222c228861109a653cc7b555399da654de1458ef0aa6b16ec1e295338ca617b29c1c2a3270554c62dd85ecaa5f015c9e94e858cea)))) (q (q (ReplayFast.packedGroup 6 0x186431848bf8c3218b245ec6c30b2920b630b83e28fff160c11147f98c460f923f5d3fd03e11f86377876e8fbf13443e287cf8f161dba3e2c4d10d7613223d7c2db05a915d61ad82d686331a3c365866901b63e7422743138f3e1f3a16fc6cb09990aee363947a84c300d40fa425981ba0b1c18981f48417083c15d87f90fc1082601f8109040f00740534205845607c20a6c4e1266d02be02680a9040a11b410580350b46081c057814d1bce373c6f88f6b01b207d43e887d90ff61ec407c8153069a384c163848d0cde38320a6c2090b4600d4236814d1c7e3edc06c87d10fb2215c3d880f908da12242498f5b04b23d720a6c2090b4600d423681eb06d63a743e887d910ae1ec40a682dd05be036407c94d504c10b7e0f5836906da1f7a104c5a3006a38e478c8e9d0fb21ec42ba81530f5d05361b481a7035e0dac10440af8b4600d42368369034e06bc1b587c5015e3c647668f311d3a1f643eb87b111260534104cb69196a060c29b834f1989053678c8e3908da0b7c0a68f2b254619a4170414d9e3238e41048f191c7211b407d836b069e053216fc369181d0b0621893e68413054c160414d860653fc34940af8b4600d423681eb06d20db418c8e691ec6373406c8e9d0fb21ec441480f9072205140a9814d02922da47f282df069a31dc1ab8209199e02bc29887cb19962224218855a863307ac1b4836d063238fc3efd4c91c620c9474b8c76863319ac2d1803503d60dac06c83191f6e1f443eb87fb11260b1434782dd0d960c6c799431981b219ac2d1803506323a723e2c5a3006a379c6e78df11ed6387c06c81f50cd60c663e887d90fae1fec3d88893058e21ec170c3510d21081e1058205009a02a41038e8b08da0c643eb88930fb21ec42d1803506d20dac170835d06be051438a80f901b23cc478b8cc30d961a4a3d7c4931e5915d623680f901b6122479543198b4600d47de81ea84c311b424484931e8a3d2412cc50b1ba9081e026820b0b4600d4102846d01520c646f38dcf01b2081c70f82590f5e0982103c66b01b207ac737820686330134105820508da02a417082bf06323cb41fa8f2686333a2ca6481eb06da0c647728f1304e60a2c5fb42d986ea0b64368431981b207ac3358207045608bc7568f1085c322fc7328edd1c9a0fa472942c1890a3cb2130c36906d607cc114835f0d3a0c6212cc46d06d20dac07c814504c1082e102846d009a02a478d8df71c860964105426186c21a7418d425981b207ac7458f870cd6550c103420b9e3607ac721820b05ba3cd406c80311ea2096474e856d0ade53247698279064a07b416382030ffe1fac13042599ea23c6c72180d9006211b41b587d90fae1ec444980f902a63dec2498f87063616843358ea0841707acaa1803101b207ac12c82c0840b013405481eb117a081478d8df71c86532401880d91da6082c17095370581100600e80a28653168433581f3058a0c4e3fd87d085c3550c0f542c185821f440f9856f0ad60b143ef820c858349ec3fd83128417082c6fb80a91e3607ac16e8f3505823e1c37587390d4d0b0623f8f7b057f05f412f4259a99254e2105cdf704160db463e420ba9923b4ca9b81ea840f00c42d0825903e5081645e804d015207ac01a85a3040a379c6e780d9040e37741058ded05ba08b40f987d124f61fec16285730cce19bc1088e0d009601446fe836906da12b41de93290b060074138420b841611f42408e131c3e1cec663420b8152379c1038ddd01b2168c01a837b03d60da41b5836d1976332463e82c1040607cc3e887db0415081e06c820703d60da41b5836d1976332493a8c7c840f03642d1803508ee11f42408e0d1c26387c33a82071bda0976375930a840f07ac16e822d03e61f4493d87fb105a0b140f085750ae60834108825d009601446fe84ad0772118c20084d309c20f5c7014205840a081c71c847d09023cb47ed8f30840f081410382bf05c211f423d846f1cca39a43e28e5885c3081410382bf05c211dc24083291fca3f7c7e987c58b4e1e6e33a86e90d510ca624082071fb63fa475681eb06d60db47a682dd18ea0a2c78942e183d6397c7ed8e6905c208ac71a42e188ea39642d1803503d607cc19487d10ae216e42df882d1c9212b41db83bd0802005c23284d309c2393403d83d6857f07ac11785bd057e0b8472f83291fb639a2194c5a3006a0dec0f581dd0cd611d40f98e590fa2222c307861129da3932170c1eb0b7a08bc2d1803508f639a4a6b8e3d05ba07cc3e8927b1d2e083215fc1eb045e168c01a836b08fa12040f987d124f6097c0be8fe529aa07ac2de8f4905ba3f5c106425f86d20d7212dc1c32861081ea648e3108fa120476f8fdb1dc9081610294c9040d09661b487d90fae1ec444980f929ce1a42103c36d18fa30541518eca840b08140f5836d1dce0a2c63e42059d16168c01a81eb057e0364102822f298607cc3e887d90fae1fec3d88829112603e41c881bf078e3f3433586910d1e0b1c29087710e3d081615f8349040a3a2c2d1803506f6097c1398f12840b03642d1803506f607ac0ee836906da19ac17088b303e6342410282070406324412c825b0f350b8633580d90fa21f643eb87fb0f62224c16282c710f603dc348868f05ba0b8419481bf0a421dc40ac86d3116e1f1215fc2bf04e638d215fcd0903d6) (ReplayFast.packedGroup 6 0x4ff40f9402b8b7616f42dc802b03723adc7728eb9007a3d720dcc5bb0b7a15dc2ee846d090211dc7648e5f0371177601585bb0b7a177476486eb1c2117762bb80330b7616f401585b90aa615542db8e33076e3ae412585db80763d6a2dbc56b0ae616da2bbc5bb0b7a00ac2b585730bae1e640d48e331cb215dc01a81b91d9211d42dbc5b721020e442ee93da8b6f15ac2b985db0bbe38aa1dfd4a903e506e62a985551d820efc7cb402b8eb2153c2a987650bae1f2c0dc8e310b763b7c7cb8e631c5e16dc01580db0ae6153c2a987ad0fa21f6442b87b108a203e428584c909263b0a3d6ce310b763b7c3d68f969ba708ec0f947ad8b6e00ac06d85bd0b763b7c75c80570ad6153c2a984cf09921a7c34e84931d861eb407c81511bb600dc987806f1c6608a40f947ad8ae61eb442b845109fa142468145b78b7616f4236847708f23adca5f8ec8805700ac0188e32805716f42dd85d70f3200ac0198ddb1d6e16dc9b041b98b723b940da876505f216f42dd8eb90b721da40dc8057044e0a7c7378ebb0eb2153c2a987650bae133c26486f3092e124c6e98eb69cc7153c2a98e6309361322731c5d70eb2153c2a987650f95376e2a985551bb53976122932e9ca3226c3ed81ee9c97162c2be86309c6f00d4a894e338aa615547384dfb810209b22bbc6eb0aed374e1f78ec28aef153c2a9849b098d06a63cc81a91bde374c7148dfb0aee16746fd94971c8e00d472588250f2e20ac3ed85ad1e5a38cc1618e369c971544a798e5107220fbc2368e8b1cc537ee7258ea11c8d15de7368dfb0aa206a46e994f31ca20dfc6f787991c5216740ed8e2f1cae397472385af1f6e15dc3cb8e371f43167411c95329e5b167471786191e5a3e843164fb78ed21d6430786650c5939762a894f31c770fa47284799a9661e626fdc5530aa219a43358e5d1ca638ea3cccfb70352374c3cc849d1bf53ef616a83469f6f06a47db94b31ba53ede7db94b31c2d26de4db85ea9f6f3edc1f794b310b637ea7dbce4d2966381a03cc0dd0cde01e27dac01d02113e96334868e9c973b7c1e18e4a835339340d44f9d81c60402798c02d0b3a0a0411c81f083533cc40d48f9b892a21ca1d5c40307553e4e2ce81f09f0b19bc16e82c49ed718641374e8987860f1c76f8f929ce316f42dd8e71077e3a22712c677093e38927a6c1d10f064b241bc4e4387860e420d4cf311ca2023c0d481b11e9a05fc7b584911c853d367a68f6b87e2391a7a6c54f0aa2124429d4f319e9a3cc2717c5530aaa16f42dd8e2f077e392a7a6cf4d093221ca7a6cf4d07f63daa75dc5530aaa16f42dd8ebb077e3e3a426c7b5024d101e42684069ef721942554f6b87e63dba75bc5530aaa16f42dd8eb7077e3da27b1c0391ebb09147adc05700dd3b262a985551d920efc7d24f4d9f6221cc24c83f11efd3d2602383949d87154c2aa85bd0b763b0c1df8f9a9e8b18643154f319cc60fcc7284f2d847238da795c6771e4f038c16b42618b46098278cc5510aaa4b9a1d5c0510b7e0eaa70ec6691bea4a8a6f7cdef1f0a39347da83e91f9537be7e58f191c3a0fb46f74f198aa215549738fb507d63f8c02194e49e2f153c2a9849109912c5623688738a9e154c26447cb8de6133a336c1cb0ef6157426ed20b0da5002633587b30b3e0dec43d80d90d221a3c0df812f0cda0b1c162850d09ba0d44087887310ee202440887cb28fa002458a4e5989163962772c05925e93b7e2a985551c713b7633286289d9b15e4a884ea18b5e4d82745c54f0aa23a2a74ec5af1d2f12441c94e6f8aa21554046862307cd20ee33b82d68093012441d4b35886e2cd271fc8b70da538f62da930e9c63154c2a88e529c470bf418d4e118a9e154c2674df5a69e1a426f7ce4d1f6907fe0599402808b01140ff4deb8abe3796453865c9bb34dcc40d47999c3a38f42cd8e311bea37943cc8dd3006639941c8882b104a1ecc3ed87971c7e1b2c9998deb1bb2388c2498e1702a603e26ecc6cb0d9a07cc6f78dd904960c826f5c5530aa2035c06d80d91c2237ac340846a8f3338743cc8e6f1c62153c0d481b10aa201cc0c28e8b8e6e14e2737c7991cb2384470e8de51c7a166c2a785531c4639bc23a8391104a1e5c71f86cb099539662a985511cb11e6670e8e311bea38f42cd846d092a126c2458e171c46384438c86691cde0e443cc88269cdf06d43ac8765006a37640fb824b048237bc37993de9ccb11b424084771c46384472fc6752659396607284649ca70e249774e319c62379611481f71bb208e46f24e319cb238f42cd8e531c9a208c41588251c621fec3d987db0f2e385c71f8e5f1ba639946f78e6903e63762734c5b1049607e2732c6cb0d9a388c39c930d0d4e199c33a867708da38446f580db058a0c2c07b4e018d96133a6edce01077e376a72fc4951c85396601a80331bb23b146e94e539c9a38c470b8e4308da12541c880331ba539362a885551c93185c1ef4e438a9e154439e85389c7b154c2aa83c31c7938fe2a98555296a38f67008e3980b20ee2718c3ef07f6381a70fc7750e4133ee088877d062233ea709c77727e938369c990268cdb19b437e82c69c0707940f182529bfb018c9d34df1a90251fc5c14de78f0e4af26e7c051041d342642b87ac996b217c40141f5850a07d2648c73d16d130d638384ee96d3)) (q (ReplayFast.packedGroup 6 0x4dec927480b8ef6202a5bdc39f0d6212aa58dcb1b1a462dec1a9953a9017072c40555c58efe1582a3fc77928fd565e29384f4a84316042bf9420aa2729fca5a9596980f05745e49513054e301aae1c2b31905570656e82ab15e156fe2f095b2960b0acc1518b04ab7b55040dd55bb884a543aadcc76b0ed21d8c17e95b7867206eaadac6b306161b4aad9c77f28b21582390c51b0e4156c63c193e4ab5f03ac0dd554b8176552aad6c5790c9a4f9c57282ff0ec656b462383152ab2308aad6cae505fe518ca3981111846569461f55a3ab4656ae0878c0cab530aac5fb55a78d66043c94c55a5848a16042bf82bb023a0bf407792a104ca1ab2ad1c77f087a4f92ad0c3031819552e03f80831f2e55b420a54a1aa96528457982132a89567e1459164a8df51bc268559d823a5612acdc31115b9552e188954aab330aac60243af8b7e0eba94bc127252e1b42acbca770552301aacac11d05f5564e2438394ab2300d40f9558f87a61f42ac6c01700d51b5634486d488532a2c2148ce89b9f16fc6e74bb9857229b2197c0eb065d0636438881682bb2f24a898bb882b7056c0c5815c82530af49bb41258252063409254818326055a533ca6729022ee415a8a76ab170eec060829aab1355bc031864d1fd1561e25284ceab0b134426784850979560e09d86acab0305f41b35575806e55d401b94410535436611e823121b155fe3be93d494870d64521830b150529fe1598a7eaafb017c11253d583924f52ab4c2b32ad1556e03f955aaaf7020c051557980aa12f2533c2b314cd55de01b9554aaeb02f40515571856655c25e4c2b3179155ce15982af17d555c61518c9697930abc1518bc8aadf018c11145778aee2faaa9cc0bd2a7151f63be81c928f93486088810f1a4155060d69541053555b603084b507790cbe19782d6aad70ac4545556985622a72ab3c2a31959320e1518c82aacb336c67f8b132ac633a253fc2b1054629fa533c2b1055e299a7edd0b31fb6432aab1c1c9084a539aab0c77b03961582aafc34706b9557620f953a98af315c719555b82ca027aaacc10f27c9555e37d888c8fd31fa4107555580fe0594053555383b206eaaa7c2b914dd50c60069430a9430aac56e547da8fa52841ba554b85560c0c6048213185955161828ae0aa870aac604553d976254f45d753f3a7e61582aa0c33301124f82a9fc33304dd54f61cf8bb49c7f0dd471f8818aa770724a7344dd83a21372a9cc081053554de088810f1852130c6155533a6b21582a94c6b52a370e7c2555515857228f2a89c2ab056e2e9aa88c2b71751543e0e894e6a9ff0ae453554fd97ba4b4492754e78f064e5492754e185562ff2a67c2b914f1530e1ac85e118214efe0df93bea96b0aac15c8a68a95b05f405244dd89ba1582a55cf970172193aa53c49309a1527e37584d0a9371acc369549780b24c8aa40c2b9056e2972905d20b0ac151fe32a86d328f722dc4505477869e2feaa2ec0b90535516644188a30ca951161ac8311162532c615982a31961510604080a2a7b715f42bd85790ebe4f6c17382d5002e04ec1138297068950ce0bc8208a86300540355425868a516c09f80a6a82730841a78c0ea813074c0bf54038cd64b029fac11127c94f9e02c83baa7bf036472c53db8ebe0d041a18297070302241364079870201e212cc66f04b14f160e59412850f0a8c14353a78ebe516210ec0c104394e4e0f49424859b1644166465f8b32197a737c4fb1cdd16de01a85b6a70b166ca8a48d7839a4f1210fc21f11ad42062e190808887073c22141598a0205629b9c03103e538ce2cd8e329bcf0da46f3536b8166502226fc13109bd4d4e213936aa5931dec46a4fe384924b2208cc1191fc54d3e35f949aa257122c89548c183aa51720efc1df1181493e3c1924ea58b02ec96252718aa249c2996c1a1035a03524cfc99f135a10944cd530d84fe09cc8b65117878a0f1c88b493f85460a9c49f530b83d2079c1af92fd86ce04dc1a34e1d88f2387297dc4e107c94bd69428108820f00e408352ef80b24c9a969c59b006a374a964c5a70dd24cfa95ec5c30b8a1dba93ac52d24e90b8e35982e2a56314a42f2529f810201f414f527588aa492609c84f2a46b00f403552338b0e15fc30143b980c20ee2891c1ab03460602863c017022e527a840c6130b4a1652813c25100e13fa62e583ba9fcb01740dd4ac1886210d42198ac09fc7086417d40b783a602dc0dd4fdb88f612048634fd787860f1c8914fd39fa60f0c1e092489fa748d41e392329f9b03647174fcb849e04127dbc67b05ad3e5e2aa80bb03753d760e48122923307941c285d303f5245e48b89190b2928ee0e181cd039228ea5a0c1d103922d02796c34d16e92dce1a68b729dcb188c046852f07c93b2632285949d8715a40d081a509ea1d7c3f24443855a02ac221944525f93b060e2878328813aee3c192d29d73022c27383e49d6f02041374e7183ae03524dbc3cd079216ec4db4159825e0562737c8d12866156a0acc1c502b139b60e193849cc70acc15c8a749cbf1deca3b4e1d8062387272cc66b058938ce1e193529c5f00c494f81f29c57529c65d4ddb849601ba459c1db11664bec4604bed88422fb23e5c73d06cd1eb61ad873e8f3305dc9e145df8bce1a3a2eec4790d1d15de5f9842517dd06e62ce82391f42) (q (ReplayFast.packedGroup 6 0x14942998c6118ce2d7c08883d1025e06fc203523195be01e432093f50bfa387c2d687570ec6508437982ff062a48c460d542185d20d629fac2e900f21904321914f0bf6387c5d4926f8b62190c2bc93791b5148c63ba81cb0ac222043dc95ab024d453e5dd82a718113f4e9188bae8f6f142428a8c6485d301e43208579229e17f41748c1127ce1eda691c3572afd1ede32093db25721eda424c41d15cd1ede32086351a461a2456f8c1310921eda174d3db05d1317e8f591dd0786474a174c0791a42190470f86cb0c82190c2bc86350ec6304456f93e718be49bcace82e89a4716b47e98d2285d3306c174851523d14f6e1888adea73f036c7174c5f98be56c40888c16a6a7121c25e533b86ae2d6a174c2ff0d961c542bd875f0636306c56f8c132ac60d241ab9413169e4f6c09b81d328b60d0c136808505d256e295cc41d182548467e9922b078a484270fce1f1835317e627884918bd49be60d8adf28e63032918c2a717f945de1538bff083a2ff28a7c0790c863bba6d9cbb1083a2eba6d4cda91b65403e3448c149ef70a9c6024eef97ee0a9c5d44e1f982610946084df188aa0aea6d9d1290456453a58dc51503962c6a6d4c2390466435a390c7710d121c826c3c51b071a0ffa692c05700d5348e2d685af2441348603c86431a4229ac1518a7a947f0a8c51f4d21856201e432195249a3714bc9d54d1585522b72685c2a91809320ea5286d0985b0cb41354a5f8ef6158252ec09316a50ad615a8a5d055e0a9c5344a5d856a29741518a5e856b0ad415895089747047417e4b1b96ee387a553c11309512a765a780f3182929fe109825291a71dfc9fa486ba0d61b3483647dd8fba3fe4139900e8fbb0a0413b90dc8f7709dc7fe47b7982e12fc60a440987824482171c43d2b7d083e21e82e280f3083c03c95cb18390f4e2b481a109e5083e03c820f16250dc6777840885cb0ac4527420f8f6e01e42d285ad0eae1d8c15881c9041e1bcc18a82ff048a0b942618d21024e1ed443283710c9a0f4c54e8aa7152254a455a43d380ce538431743718f6e15ec2bc864f14fe019ca5042e58b4a16b43b187570de60c54641864d19b6330408782ff05ca0dc467f8ce9084a4f92172c2ff2ac9083e3db80792ad61edc03c85ad0ebe1d5c43580b907a6075c317820f288a0b94a5a873e85cb19340e4834905ca358c6c38da902220e7c09393d50f6a1d0c7bd42e586921df4abf935304263482107c5790c9a4f9c2d785a50b5a1d8c8bb84bf1746075c2bc864d27ce02e4033806503920a8c114859711a604340d5811716364f54abf81270e86358c6c38d251b321ed43dd841d071a201c41b921f07920b941d083a3041e1f742f54ba386220c0c6924b1b8afe15f43af875706920d2c1a9873f24de14d41a18b8091a716042bf857d0ed61da43b184bd28e21ab4469846887a721ac3db80790af219349f380b900ca16b43b184d1099e45dc1e98db1288e349418184db821e56c21e9c76b0622136c58d8d15021e55fc1a983d31719136e188875f0eae348c087957f06920d541a98db309b62e8a58dc3110ed61da458d842507a6346c6f8810f06a655fa58dc3112a7656c4a39834b021a2c6c68581d328bd21ae3db8079190521261cf8b7b0dfe21ac0c788490811255e5a09128914310c4a3947b780f2307237fc11116f6195695c81268bb314641ab94fc89b714dc39f4079856601e4a8844ab8d9a518a1e9c1d328420352171c1cb2b6501e603c82e2864f0c14a4d42e3856653fa03cc3d30b4a16b42bd85790eae1d8c03394a10c9e18bc03c86f3048a538203cc2b30af24f9c2d885a5246212ac5728c3b0eae10842a681c9188e255c3c085ad0b2e1d7c31a86551846043c359957f024e51fc1a487b50bb21cfc403886f111a13e4293853505c631045a9832707a204bc37f807909b519560e48c470f021d8c8bb8c3f29864a6a255c7810af24f9c31a8763086612ac5738af30bc219544508835116e4ceca4d8aeb22ee2b82255c5ad273e1d5c0eb81c90f021d7c31a954118a230b4255810f18c24f5409384bf06921edc62d873f10820e3427c83ff011e4c02aa0c5e128fe4a6c32a86b31852228425f8835184e0e341e6539f80ce084ca7053538ed61da41a49541273e4f52436c31b04a51efe07884a28957043c1cf86b5095621ac43688490f7e4d4c0c78126a9c3075c98093cd2a72029aa5ac531099952860eb876b01760354aa593e9014d0f4e15983d2a2ef16c42d282132942094a731cb4104e62ee68bb83c322e50f4e2d285ad07a652d432687570c6a1d8caa792590f02398cae394cf0de60c5417f8bb92ab254521e9c2ab07a610dc6028c430c9a109c62743d38b5a16943ab876307a61bcc18a82452b52517460d82ff0f0256b4ad18ade9faf3f4c9104b419fae446a1e9c5a50f0216bc2d885790c6a1d8ca70864d27ce0f4c5798b41188e31b462895b32b8a21f4421923127ca06640878111081230b463083c30426474ca50d5a528b948c617f94a104a50f4e2bc86350b4a538432693e70b62165c31a94e10c9a550c15582292b9a310c57785e1062244a491891eb03de0e841d182450fa20f4c8a755cd8c6a571c60855439876571c62754e1a9c25664ae3954296f704445bd55cb855e2f62ae4c4f509de04f499455c78bc20744ad9537b8f06) (ReplayFast.packedGroup 6 0x2b7c1ac87b7183525de29592d68f6f1edc4bb93770c822efc03c8d4116ae19d49388e1f0396297c43e884313222fda5abc7b712ee4ddc320877b03962efc3af875716ae0d2483f873f09f2157443e884317ee304c20f899096af4a449bb49778ef6072c3db942100f21d7c3ab93db16ae30744bb9291069230340878d410d321cfc27c93e30ab9350631f863d1a814a46a848c5a92ef1dec0e5875f0eae2a744bb8349181a043c359812319061ee434288810e7e13e42ae4b57a7b61edca108bbf00f230742688b5718bb3dd41a4863f0c7a1d7c1c0c3811a812d5e31f86410c7a1d7c3ab94fd09f22d5c1ae873f0d3231725abd24f103221a4a7e863f0c8218f45ab8c5daaba2572605c76b0ebe1da43b1933d2522079c0f4949a96af1d7c3b1869905961a0c223845b08ae521462e850116ad25de54e924f10321ee409248898a2e53f23dbcc1b27b6530ca9b888909a2508460e86410f6e30bc70f94728f6f508460e80790ebe302ca0994fd09f213fc4bb894d0f6d302ea108c1d0c7a074c5df80790ebe04dc60594fd09f213fca0a945b261625dc3dbc75f0f6e4cf2605c349282a0d123dbd4fd0f6e13e46c347b78f6e53f2444d421177e307432095251112302aa92d421298654dc60e8641177e01e4a9d94132a4954ee31e81d30ebe04dca508349261653f427c84ff282a25dc1a382cb267954de61085d9169d0e06165834107020d0aa92ce1f18b52d462ec8b50aa2304fc13655098c82387aa70c95312a24cf2a6cc1b301a9526ea4d82fc92ef0e241c384ef12d125d64ba89770b29345668a8a3ca98729ac5df952498ff14dc63f54a18c7a1d7c09b945b0686079c13682cb294152d61548b4ca943008499e549b83560d1a807d00f1841520601f8100a8ff184c315546383ca07a417b54478c3a37eaa10c65126ef01e49185341a902048a3a8c8710ea14bc61dd82baa4df170c30152318c2618b2764c6491d911b463b886890da1453e0098021014d398e32186470c5537c63b5876925e9361e22d92488227044ca8d4d41929e25342ca4d21953a305c34b82bc9a17084c18a95949967043c18881c927c532be18894d8994b07a41c486810b2922e610988b8920f2414483859492bb25744af859492db25ac4b685949947059c0534809806e01ba15ec6b502261d7c3b1886910120af263fc6990e7d31a61658342979b079c0f2945c89532a7456f42bd89524ddc22382bd0d052efe3218647176701e431642e985460ba258dca7905523022584cd0b14e92c0e04b8e6c94fb0a9c5fb43ff869e1bf4344871c85d30ac453e407996060ffc17480790c86189c1518b0896070ffc17480790c4e2bd21ffc0790c4e0ffa57fc08504d90ffe03c864305d22bf42fe8d210c8215ec2bc85ad0b6216bc57f83ff03ae50541518c9b194a10749f38b019cc6255c139917a87ff01e43218afd0bfa19042bc82a30eae1d8c64d8ca5195e0ffc9f3895704fe316cadd8cb305fe1bca57fc2e9184122266248c53083a22242684afd95fa0a8c1578bcc95fb302c1538bbc936f10c420f8d40932731bc2128c52908b137c422936a9323304c9b58c1891131d7c31a876318e631bc629877b03961584440887d10d2210c5bd936b27a2501c6318c69073a0f3c22a887f89ee06ac25e43ff994a326c2128cae85d30ba415183fe8e9302cc1b8c11306e10ffe3a480791a420ffca4a82e90c82190c2bd857915fa16c42d78afb083a4f9c43f838d15fe12fc2928b0107be4d04581487fa23609cc140887f22e51d2603c86610e9121fe6fd904e8e930ba4151807907fe16b417486430eae1d8c3a486f309860bfc63f877706aa04449ea474980f2190469083ff05d2525443f85ad03ae1c5432185810afe15ec2bc874913220d9c4448533099926464208355241122263af876306be0d9c09b817d01aa019c9f381b3016a523425e826d01de0d1a3a4c0790e2a190432185790e9212fc29983b706ce210463c8c7b18fe0d541cf91fc8e931d241ac487f8c860abc5df484198f2107463d47498d1231f21ffc2e9054601e41ff864315ed1be620f8431163d0ffe17480790c861d5c3b183ff0bf616b437982ff0df2072c3ba85150aba222440f835506e90ffe17480790c860ffc37cc2a319011bde15182af178d0ffe174807917660a8c1ff45c18402094a1ffc5fd0b6208a40e587750c82190c32885970af218d428a914f1946264c4c88c9906aa558c20f8b1b25e20bfc2b093e70e921bdc37c8253110221fc6f88201106a210414089b707fe361c1d085b70b812ece03c86431766453e0e587750a2a1574444881f1fa70d5418892fe9be316c42d7895687ff076c140888b07fe1f441c781f296ef2ddc9d84c5b862254ea1b8c39f0d6a0dc25e5c48509ed2ece15782a31795201e15782a31785101e2678df109a10ba6690807905d248c45d98adf0bfa16b4a4a85570eae1d8c20384c30de60bfc18a953702531c543af877703924f54093834906ae504c3da8c0d182e2d3c09b8343100e04a2203c5fd0b5e16c411486410c8619442cb85790c6a30246288c47016610749f3840712ae316c1c6921f241e07bc2dd9516976701e491882e90c82190c8a785fb098a130c7e98bb31b660a9c20e8bfe976701e42d785790c820edc9378bb32a7a0e3490753f590922b92203c54d097e))))) (q (q (q (ReplayFast.packedGroup 6 0x29aa42c5e10cb92c9e0e881c9164d24867eb8920a187430c23a90b0a72f1e041bc5395897a133a957d0290d9a40aa7ebc3111fad196e3c0865aa11b4abc84651a1878a0f1c8d05365871a365a905d395259d27363bf9364923f273448f490b86220c14485520383a247de3c193968caf1e0432b9369271d30e61a9834d187147ce83c951120f52b8e1a9834d15c52b2e56583f507d647ca565d20307d247da4e7c1d10392070c565445989a21164267420b8b7e082a490c9cf124131e61548c7888b7116c2a14e5f87e2478a44ec77b2416397a288c6890a222272a3ac05104214e6e28f939aa84314c439f5415897a13323b4c769004d4fce01b8d24a7c703bc23453d186b20c4452053bf8d6613729dec05d09794eee1ab93818d660c1465943af80a20eba9a0c03700d513763be84dca61b14cc2f24c638cc2318a97fc1a10ad14b2614588b282b71f1c0ad52b986ae32ca956c011003e0282948c6532591493e00594f0830b061424a817ea423249c2664c5598aa42ee20f843113cd21fe3af876310fd1be637c8b27083a2cca853c3c32a613f5e182890c9e5b070c65949cf8606273a4e6c3031399082e028820a96ef14645bb4eef8b5a18a23b4c76b0ed2039cad74e3f827e560a711c2f9048a0bf21e5d3f30795361e1228e229a4707a407586ac9a43133c08e831a9a231df41ba4ccb81761052659c77d1c7d32a61458dce994f169c9374ca58b960eda651c111021e344264fc3590622242264eca07083a27ea63fcf2d199531de1888b0c98eb04042514c638b4a49ba62aca03083a27ca629c75f0ec61644341845d004d28fe3b5875f0ed21d5c51f4c4b8c360f8a5dfc07f00fa06ea5b7c76b0ed20a5c14c95bc96cf1dac3b4888f15fe4ab202ec05d07752d8603f8ca295ef18741364a81811206ea51fd32b044d1c5e38b8bbf02260a8c57b498585462bea38bc11305461c5a4bfd30d222609d4873494996de10745b6455d8ee214542ae47178e2e4dda2adc41f0ab5249e29994948e2f0d6451f8949177e1c5c4938b6111123202493c7170c7a044c03c8a81130a0d241a58b67124e25fc0e985370fe237ec98d4b678ebe1d5c63f8b60930b0c44320875f29fa557427e898516ce261c64f812126792a0608987170c8201e4540834b189525fe4c0897f2679312e3208a8106922d846258c7d03921df42878cb30ab9312e63a94a118ed2a0618894fd2aba143c64e48898a6a525238bc11311121c5c6408a7b8a62525238bc77d062206fc1a98375103a1f1c38b949509f2149c1c080f3194e025c9c0471786221df438b8ca891130c4408983531111249e49389292679297e0d194d8947f18f403c863093270c4452f4991856228fa4bac63d0c61252608982b112922efc53d49498546044a483c2a305622a02447c61d04d5211e30e93ba8e2f0d4c079851d0701129e079851d277d0f26a5286d286e3015408f42bd822255fa094c69909a1048e140902e824314b46c341138246044c2628c1b00f2048c9bb88470226180431f86410c7a2efc3ab86350ec6048437984c10d2e1a74253890712ba0f244a4897503961dd47eb412182464ddc4238113177e190431a83150982048456e8ae715c22b946918aea824318d45df93770c82211c091811300f20bfc18a812109821a5c3c181d1098a1d7ca3a8c1102520af4a8494e70ac254cc1a488811a4214dc43a42bd8f0607442a38635182e1ad415e888f103222049278bdd0ac21c5c4c94129984a2fe47eb8c28824318fc320863d0c6a25741e4894929c2348c26084a6822701e45df812326ee211c300863d0eae1d8c65294c302261bcc09086950c61048631f863d12da3414a4a41138c8218d418a811315ba2b9c5778ae115ca02cc2618aeb10920dc2089c64105fe0c54777811328ea18d460d94950392304409381290f6a210c43281211896149c4c84c4b98c654a46294121984a2fe40908c28822751d46258c3d18aa309c0e486b50caa044a777c4c31835329603c812326ee211c56f863d0c8218fc853855709923294ad08eee994b1d8c08c92a7023a3fa465284bca14f2b7c17f83151ddf155c3208e1f2b5656c24b2c1112b6125264ad89590b29211e5df8eee906b1e0c9e244a792ca258c99e43c99296252499e4121883a0e7c08893d1108e1ee441a886902420f2423b84a69faf10941cf8fd70ac142562e186069faf4ef49e84d4180320eea691c0b3084a0dc2682c7370c6131769088fd68f6f117c341412395be0d643db812326ee530c03c863d292a14d4318499197ee304495c899096b316142c5864e82471edc09180791a8218f4a6194950a6218c252fc1111a4529462a684df0e021d421c0c1bf14be0dd2091c3810f6e3504320863d177e01cc54e8123296a2d5452894950a4e2d641ef83d116a6107485d4123953a01cc9ed83810f6e3504320863d02460c6ca6194950a4e0f7c84a819398260f4460c4123a7b60e043db8d41177e01e409181bf153a525427c85270efa31741ba8c19103a04bc6824123837e2a746a08bbf00f2403c3be8c5d06ea206440e87b90f8e048c0c9851d02ad0e066a0863f0c7a2efc03c875f0701403e60082a914e50e069ed836700e62a74353900f214e4264a09838106353506a108c1c96af03cc0e483570a3e4bfc52fc819103a1ee43e393408f6f) (ReplayFast.packedGroup 6 0x1cc4314485390a639ac2a4854b2c123e2401983f707ea0fa47108fe71f72185ca768fdd01b611dc226885d104e0e442d194b31d4d58262d7839326c2124471083f91fcd01f603e80830fc90ea62a6854b0751581e11d9372ac0b00ec037560388da0e52affc5490a96036c226485390a63e24aff8f48ac0303940134c838622320aaffc85309323e22afec17726d9214e42983f71c41214e01c8dcd0a8a0fd41f48fe71f7205e430b808325be028405d80d3250a52023eac44510a61f52afdc66f058908162d182048abf1dfc2af537b83a24deaafcc6950d363b22afbc36b0d7a1dbaafac64301f5433e3c7937f219e49b494f958316d11fe604687f8abd3018caf455f38bf617d42ca55f18d761bcaaf7c78f0c8215a40d28418abdb01e49364401801e1002929d253044d294eaf58a6b012e294aaf5c093012a2d3a52ec09514b957a62e983baa80b0cd4a0255e78c864a4caead5d5053957962c1857b0c11337e66f95e119a5578e4dd95e1134902f600a80bd044a4a4aaf0c68906b1577e94495d707c5577633e86790edd576e35f876f0cfa12f2aecc82d2512575e05e829eabab02f413755d3a646171c02e8063252504161268104aba3172411255cf8ce619c43b755cd848a01c2123c247267d572e2da86aaab931c241a34293839a0ac41a58376816702cc14955c78b4a180a905c78103a210f490555c58d721adc2ca55bf8f164d3435b86950de5033e0e680cea71706cc20c40cfa716033a9cbc2b9272d56f632095bb8f1e1992adcc08f02fd56be3a6865cab5b0c44967559d83a602ecace80d4ab57074ca0495a58e7a0602ad1c01f07c9567605d92c50c821f943c3866529e6171ca759270ab2f1e1c467876f0e0e4b62ab5cf3f1bda0fdc79a55698302023c05754ff817649b475287e4a26b167c43d866b1be9433e05c8e709097212c89a823b046a433a652c3b7194a53de2e7876ea9234af430152259bfa0a843268ca4a1975274013914300ae0a827edd0cb244a3f6a89ec22b046e44f2a42c1cd23dd51ee0e68376902b178431c8815292142fe3bc9484a16f42dc85f544fa9fe307262cd1a5237611f48454a7394e60ae41588c58a45755a453782b9188931c656182b118e129ce55582b314e5432e865922a9a8316246a051c386aa337a4adc2b32ad525664ac895b004d42462c2805ca11f42448d491c30902423aa03c57929ed4f06036805300b21062217c42f2781212e8c7959d21d92056a3d865c8fe7187c1ef429183a2482a0cac5fb0bea07ea0c7c32105f1062e151834b04ae1e0431c818b0522063c0ca944e83171fd43f9880d102a0cac0c5938e8fef07fca03884b0fed54ae2fb85fd03f503ee30080f58f161992001c0fb000603d2a15c5c70c0d37ae3bf81c51bd5170e2e1952aa3c305440aa9086a16f42b41e190b696330c341808b18974b0d3c5d24bc7a8562f1a8dbc48104c1457e814827b22bd317e8d5902907e246da61ccc5f187247641e091e09c3b168470e538383a24e0a9aac17926a952863c494a0ab2b1c1cacb4d0b8d7a342a863c6bf218d048638581209a371c1c68d556f8d8e56529a7c5d32add045e08b934e983f0d6c60f528b870e4a2a819d03b20660f0c818557980b255e2ac1c0372b0552ae3b5932d295603526eccdd92b8944d689a822d21f156262e6958897e719845f9559d845e44b2ac1d3cd014d55961fd83f5206d558e36691beaabb003c00b806ea9cf201ca738b00aa9f4e148ca42878166025c143554587ea0fac8d15529984e080c6004a2b944228ac2248a1297d7186c1ef4be997d610dc5f44da99b5254a2aa1c011003201baaa0c0591fd1530e2d2862c992f530c15b82a7192d54ee2198d969be300e46f851ff87820f1c8ff5531886610c420e8d828f7b049c3de8372a9df172c20593e6a807015c111505f8ebe1d8c25e81ab09e52e661f7905e97072e645c1524da0060fa480050cba49a11dc86551c1806a53ba8d3c02f280542368d3908d2381401e814822f200d5496a92919c97db0fe41fd91a48aef15dc21b8beca12354c4848847b211154c623f847d235932ae15382b7195554a687b91bd045e44caa92d0ef045e44ba9a5d5c9105a0074994934a97072e0c2108b8c9a0f02cc2a6936b025e341aa2cc5cd044150ae15382b71959196e32d9396a6d31dfca2c855e870303cc1c052b3959a0c445dd51ef8cb64e3a67dc1c919f5196e9b4865a84b30c9412c5099a21a0fc48884bf18b5e48c25e2cbc505562fc2130c2610b4600d4a15509789221cfa849d093213211d484b42238b9a088a8edd2b30b42168c8d651d5a3aa120423b91eea3ab476c23c91d4aa2319ac3485355807e123c9aa51a7a38211e424091a6840f003c10354f18cd21a42a73c80708621bda5f3cbe7083e2fa25f9c5c30b4a181a5e3cbf305562f1aa70d15f233a09e487c54d98576133aa61cbc305562faa4fad4b513e210dc4fa54b5886210cc51854a58c8a4b6466554a18a6215a23b4c1e90ed14f8e33493538066120496051b18d024f8a8d0d353234246ac1e091b0a6a746948d783c32379379625684c89bb31dfc6f24c318f0237649cc4b99886610745cc4b7d96fa0d4c1a68c3096fb2d4c1a58b7c995f32bcaa28af2a39f13449a984ce9873317c1e383c5239d2d7661c8b5d06962e02a4dc011003e)) (q (ReplayFast.packedGroup 6 0x152c334819d1c8a03847b383a910622174225845308da1a1a0cec6690b3215342a384790062112c430885910ae1f6c42888ab03e61a3c11485e300e2031c22240e180b2214c33485490a9600e4035819d08a6035c070419d818e15342a3885910a20672070c03900b201ac1c280dd1e3a07a4013948d0202026c0e980d48133160c31640078006214c2a4854b078e0f14a588f6700b206e42cb8e810bbe3ddc33480e108e211e47be8e45007201ac06387a5020605140bc817b1bf23d4c01685b7050a1f443ec88570f42114c00380988f4b00e433485490a96035c00e845310c21f6c2db8df902f2029a2efc0591b8653ac25685851c72118c994813d001e03a403584c903ae3e5a2cbc0590b323bcc32982c31e6e1b3411e85970bbe17ac44a87fb10ae1e947bb94eb095a16142e9846726523ad478e80d71fb91e962a4854b0cd211e42298e450d0f035c08345df807601642de8eb5048201ba2cbc05905863cdc2eb85971eee19a422588571156197a2cbc54b0a8e53ac25685cb1b1a56ec6c741b9878e0f1400194b11ece01641c288530b3211b40dc8f77090a122ca7584ad1efa39142dc85d30b963ad42918f370d9a08d477986530bd6226444986930e2a3b322a1c6cd0b321f5c3e988930f2e197c2cb86928a47162400188530a92151c1618e81006208bc45287db10f2226c45885430cd63c7407785970a460fe41f581451bf23db4052880901061ab22cbc5b90b06166438a86870c5219442f545438b0616642eb86910d1e1c5436586292b76133a161c03b1bb506e623680590cd2112c42b88ab03720384740865f1bb63cda070c1b90896215c45588610fb619a402c83851b8616642a280e11c8a4bbc114806b0b6e37e406980d11de64b3476a827303dd06e62258857115621843ed86690b3200e401d8e4501c23a02001c5af0005038601885de8007214c00180e11a1216947c185b11d0206e46fc8ef30a9a151c3298f3101921f520dccd090a9a151c0dc8f530e7a05f4a56862f018e1944222884f10ae0b0c77995ed0ea61e3c2a1853f06c6050c5e541b98b623a042d28f831a12165c779823904fe07bc0dc87d0833b067422245b79e623bca161c57b29da3e247bb40e1800603842d28f8281c3000c7be885307f216c474080e11de5098601f95fc81c337e42cb823904c254d407042619a1222540dcc795075203860708f66833b194c77940df9ece16ec1d48795112a3e84779400390a6364c0018d090afa15ec2cb85b107ee0fd41f48e9f1f5e385401a92df1d463f54065912b1cc212042db81b91e1d032e01a8f9928ae0ea4a2688331dc21f6c1618f0e80070fdc0018d9310a634242cb80cb033a11d4751844b005200cc42c882f07520fa42d885810afe15ec2a28db91c4e3a1c746805902f2020c96f802701be3e8a0cec003019615ec2d88e9929da0fa474640cb8b62375a001cd9310a634241fb83e90b2e00d4751857b04c218bc32888551e1202940a281791fd600d42a68191033606742a38481072216dc415882503721ecc3ed88510006581c22287a501953c262cb80351d4615f42bd8e0f1c0a4bec270801d090a11a242ac6510b2e00d4751857d0a9a151c0638445109e215442887950fb620941d4839109023f9c2cb80351d4615ec0f982391e123bf2130c3e9006a15342a3873d2382031c130865304721114a82885484c3165c01a8ea30afa3bf49548e0f1be6138424787f91ba2377c240827904c14aa62cb80351d4615ec784d4ed1e1147062cb80351d4615f48e08e051f560294200852f0a6e11a28e0c597006a3a8c2be857b2552383c6f984e1091e1fe46e88ddf04f212048e052a9a9da4b6493880a49fd7393ca768e5a9fcf383c6e8912b1bfd000e24080029b27214c6848d92891f123c99b414d891e05327eec2dd1cb13a8e23a8fdc9b27364c23d847507ee0fa47514d938b2e0fdc1fa83e91b263a8c7eec391260a112a751c57b0b4a386c7f08fb329da3f62225c5490a9619a42254d938b4a00d42d88ea29a1315ec2bc85a51a120f1c1e08f9f27ce55b402c8d931b960fdc1fa83e91c363f847d98fb909ce4b626c9d34107ee386a684c5a50af215242a58f83078a3d9c02c94e9095a3ddc3348d0900e201ac1148029007200ec7228e8108f2112ca7c88a49a1316947c183c51ece03846fc857929d212b47bb866927ce0164ab680bb1a123bcc6c988610fb63cc42d88e809b2715242a584530896035c06d846d28d239122efc5df114934263348dc30b0215fc2a485450a9605140e981bb283a00a401c8e4508f2112c68492a281c315e4a7493e700b2370c2c0857f01c24d0405d809b03a6507a070c0370af24f9c02c956d1b8616042bf857b0a8a03847be80a501a63ee45df8027027a0fac96c8f6c81c300dc2bc94e9095a3ddc9f380592ada370c2c0857f0af615242a285471f46029405d80d31f721f947798bbf0c82194c01380e1027a39146d68479097e364a7dcc0d31f2d3e8e01b92d9081a020c27392a903753e2633485490a96114c22580d701b611b4a698e449d4f05e49a84e6b8106009a710cbbf01a64d026e6c081004d214e4298dcd2c123e241e385a51fd537366e696091f1137364298dcd0a8a0f1c1e083f707ea0fa47f58fa31c423f9c7dc85c7292e102ca74861729e612cc272876f254a) (q (ReplayFast.packedGroup 6 0x353c21a8ab10c2e152c2a4854d1ae210342a38d9d25b239c22cbc387000e000c2a485450a8e185c2cb85df10f20f7c1f2800d003e021c93c8f831b861e8444d84190f4a15946ab8433086a36b455d81d3254a1c9c29f489b8a9215142a387570ebe1904a4884c31aae22662198dac90f3165c42fc61710bd21562e384188bbf165c30b88550bbe217e04583e490ab151c2cb856510a3152467c484f8e9e06440cd8747253120ce3b1840b0979177e2cb861707be177c2568833036e1dac20c48338bbe12c430b85450376021c97d45df8b2e185c42985490a8a177c24a92d907be215423a83f71a8a36d41e08dff0f4b12d420681ba8bbf214c2cb86170bbd178e2a685490a8e35ec25f8d668bbf4b641f2808710aa0fdc2cf85451ba236d401981bb1d4612d41e08dfe8b2f185c2cb8527000618c22cbc8330006185c2cb84e5070e213c24a852d0a56178c3d285df1b6e15141fb8dd1254a12cc3d092c52559177e3d286170b2e214c0018833109e1254260852b0bbe178c296859f071613940198ea307ee0f0442892c5014a37fa428c5c70c12214412780ae90a312cc2a292a48f4b214c42785df0a5a125441980070c2e165c2cf85451b96399c0198ea307ee0f0470d8f9f096a3e8a2f1c0030c51177e427852d098220cc2cb84e709ca138430b8387000e000c7ec88510bbe180c93785c70bc5177e1c388511b8e15142ef80c70f4921462a384b30f423e541e089f08f4b19043d285e28bbf371c2ef484f90a6165c270884f090211d472d885110ab0fdc707485182f200fc9b6484f9066000c30b859707160e1c2a28547141e0fdc0ce854706d236d4a6480a91b7636f469782bf064a3702423cd970866351a419c8530006001c30b859709ca13841c3854d0a8a151c1f192df003e0fdc70d8db51c1e1e8423a92a50c5214ac2938d688b6f4af42ca459789ca138430b8387000e000c42985450b2e11b474b8f831b863ddc23c8e450b6e158c261852929221a1c1f186410ede1e843eac0110046040a343c00d1f6916de2db86870b6e000c00384e11d2e370c7c184e50c2e0e1c2a2854707b620c43cf87d4906352d44f847d5870e1e8408d84bd0b8e102c94686028f3f370c001854500220672343c54d0a8e495c6c145b78b2e11b42728617000e000c1c98f830b6e370c2a286410fbd16de6e183870a9a15142a38a010f424a922cbc4e50c2e0e1c00380030a9a15142a385970b6e12447c18dc30d0e280469d87a1254a54c2343c4e50b2e16dc2958617000618a400183870c2e001c27284e70b2e16dc2488f830a8e1e7c4f887a11b8614b426085450c821a1c2f180c70f4b12d420695528f43171435f85948f3f13942cb85b70a56185c00184350c521a1e27285970b6e12446e180071f06185c1c380030bbf198c2ef45e3a71656122efc6410a8a151c95e876f0d7e12cc2ca92c511f116de00380030a9a15142a38d6909a21aec1c98d471f06370c21986ed0ede19046cb459789ca138430b80070006214c2a284bf0ac6130c1c98f831b863ddca4892bd0896182443082290f3e370c7c183870a8a1d1c9528ef30d7e1b1c259859517c6270c7b38a15122a3b5465488d48a8735fc3448d808a47355c222c43515750f5e256848509c24bec2c58462808300f49fd40078082001a12ccec90826106404180c3004d07ce30a861709dd06e630b859481bf121c9d64041800652c2003c0070082037a065c48107ad0106429859900060fdc1fa83e904b201047d780cb0c3206e422281f31ead11162a685470e7a52b431780c70ca211120dcc599109e21443ca8857104a0ea4291844b072200cc0dc4523890211d40dc41f38b32150c7d58523090207ca291c5990a863eac2cb85230722208c242879508ce0ea42568f8c8b2f0d2476b8f23250e0c942428d268a873a8c291c03500663a34a008e4e819737142cc85450c5a18c43c387150e7a3d5c06586670a4657742cb8faa8a47190ca268efd0bbe3b5a065c62d0a9a032c32186410c7e51344ae8efd04ea3b5a065c6310c5a1e1c2eb8664808316642a283870c2e53cc96f862d0c6219043c38523002200a4020803f1d4602bcacb819d0a8653b4aee8e9f0b2a173c06545438a96151c7ea8e5b0a4e14ac2408d8c84b315147028db51c2a185c31686310f0e1c5439e87271be6150c12c85b70ede190c4238de31bbe177e13a81128b6f199c33c8e0f0b2f11d4225869110be22ba2a1c7871b6a15142a585470c7e1dbc2e786c30a86106404383e525f6149c2958e0f08ea36322a1c54d0a96151c1ef85271ae509661c38be30b2a377c00f81e303d24bec6eb8de91c1e00d413c82588a474db404192df2b3a028a1ebce051f5e3eac0f9d3551c9d06e62c586171f563e348958e4e80f715342a4807b0c220f5a070c641082d037e00380df01c252cc6fc419d8c5a18c432087870e0e1dbc35f88bc81c3000c2a4854701c206746ab83ed012e0fe47b68b8b1efa185c2978630833b067430b83ed1ed906760708631279a152404b83f91712149c7be40e18a92151c6208c4307da0fe47b68f7d0c2e149c31840df9d02001c001885301c23ddc1c480df1c8a06743e8879507523d9c02c94eb095a177c2e985cb08da121475a8f7d045e148c2a18f36833b00c42cc81f304723bca06fc48b0bbe037a070c8530a92) (ReplayFast.packedGroup 6 0x131412c819d000e000c429854d0a96032c0d081a3034a159427a84f10bbe1d743af84670de21f9417c8b2f172a34641818b56819709640ce854d0a96032c5918b2f086610d459e80e11491032e2a1878d0ad2067412c85971182032c2a6854b170e2e542198435173e038452c40cb8006150c26285970726214c3c688c1033a03cc9a880cb1c89165e12c819d0b2d1c663c487188acf3ecc1f48f828a8709640ce854d0a96150c2cb85270a4a213c6b288790ace105a427c85510a61a2442748558a9a152c6bb8d530ace10d420b8ab6909f214c2a6854b1aaa35e421a8567082e226a2cbc5490a96353c2a585490a9a35c421984351b3e0384558454384b215242a585431a9e10cc21a8d9f292a2ac22a1c19d0a86340476145439546096612c84c3097e000c1c98543279a1e242cb47198a4e4bfcaca4597833a001c42980cb1f06318c2cb40cb87ea11d41fb83e90195165e0ce8007000615147c18dc31eda0fb41f58df91efa1c9c95e876f2922526c8a786bf2699150e00184bf07260964261819d000e214c2a685970a861d5c2b1878f0bbe180c2e3841308660e346c4851b1ef916de20987e5095a0ec40d683c909ed150e2cb8003097e0e4c12c84c3033a001c429854d0a920e347c18f6d07da0fac6fc8f7d18c616dc2a081791c8a11e47bb84ad0826150a2dbc4bf0726370c2a288c10c6208243878e450ede11e42578f768b2f214c26184bf19bd098643f841284b3130c25f800704c209621e4c70b0e1e1652130c261098612fc0ce80070e9e15340c8895d0a4e14a41e485b7165a35bc2cb8b928b6f15340ce84bf09860984003895d079214a4293874f032210d42b38417148e2abc52b859786224ae22b3c00309db1904a3f43c99ada10cc21a8d9901c22ab2130c007097e130c12c819d00060e4c00380030a9a10cc21a8567152e09842b49367034a2aac1cdc6410fc9067600380030b2e23dc27684bf09860e6c0ce895d0792096612c8d4a879315342a28433086a0f242b3caa1292a35aa1e4c38713860f64130856926ce06840d388f3155616dc2fb92dd09e509863ab878f1556180c05d885484b3213c590419d8b2e23dc27684bf09860e6c0018393070e001c429854d0a92151450a819d0ace1a2412c8b25163e2cac48783d90f121c1c3d0856918c6069c3b7425986220f220cec8530b2e000c47b84ed097e0e4c50a839b070e10cc21a838d1efa391423883f91eee067425680e50c2e53cc130803f25164b7c22f80bb2bde23f412c4567897e0e4c261854d0a92356c69f83d90ace15a43c787890c51159e2a684c31a7e15246ad83d913f215140d3856703aa16dc5c78719179513b62cb800709da3f8450e84ed000e000c6528597000e13b41fc8fe08e3311d423d8fd489db23dc2cb800310a6151427683f507f2067493f8dc30c2e53cc6848083105a53cc30b8dc3070e15142a38f7708e22e2c7bb84710896215c45584a329663a0438c82611ea51c662d084710e3253c20cec3870a8a37e46da819c89db23dc2cb8387000615146e484ed033b49e400680110c2e20b40ce83e489db165c6e488f7070e000c42985451efa167c1fb8e150c2e53cc96f8d2719521304a598e9f006a3a8c1e08f99096612d41d983b12682180c7dc84ed2549349ea7986170b2e372447b80030a8a3f54684c4af09d64a943164ca99b9215142a384751717283c0ce439b800e000c7f083f507f23e0c1cd8e1a952f3f8450ec3f51f0523de5c585490a8e152c47b8d9d07b228742cb8387000e000c4578a970b2a171c7f083f507f23e0c652d3611c352a5e2c294e891ef001c2a58a9711ee350c2628d53109e2c8a47bc0071716165c54b838700061d3c2a481910a9610cc21a8ca50ad24d9c0d081d510f22ad455888f714924b5c52c84c52bde0f642ca8ab70b8e0c447f083c902a632ca652c5490a961e3c3c48d9f07b218a254bcb8b0b2e000c429846d072628541edc46d0a92152c266878d0ad24d9c0ea8ca51a9e2a5c5c383db0126147470a93c31cc132962a58435071a29645e5c51d1ef90b7e23682de9717165c551c54d0a9634dc2a585470a9a35cc21984351aea52545514b898a96151c2a68d730f1a4d9c69b8435154516de1c384eb08be16da50ac48108fe3df24e1c60b0c12171caf743c98e9e06440cd87470791257625f85491b2a2cdc427c311109d24567cf83c11f051f3e05d84188bbf3f8423d847f1f06399c023c0470731165e2cb854d0a92152c2ef88af0f9e35c46a78433086a367c9628ab0915f15342a585471ae6354421984351b4a4b1455947cf89ce13842ef85970006214c2a685450a9614942b2852707261f3c4578d651a6e35e4219838d0d1235d46e18f771aee11e43008e450f9a4c9a457c5970bbe1384292800307261f3c42984e50ac6149c1ec88af0c8218a246acd430866363a457c5450a9610640db80bb0ede1b7443c889b086a35543448d5291372ae43448ab690f3350c21a8aa88f9f001c429854b1fb23e7c7c184750782350a2efc597070e15342a585470bbe139443c889b1ae6354420588af0f9e22f62198da48f9f152c2a38a1d0006151426795c50f9d22be003875b115d226e2728597000e158c44d840b115f53a42a285c70b9e372c3b7489b8a8a0edc65285c71b9521e62c183d9076d177e2cb85490a96)))) (q (q (ReplayFast.packedGroup 6 0xf6e188929685bf15a40d080c926ce075416f854b10f2024c21a800303221d1c2a584890216523c6aa94831a510b7e2a58a59086a2e1a065c5490a960c4459d40c98196032416f419782861c4c1a140cb8192226c06480cb1182065c064800308da52fc2a284cd0db21ba422f94e90af2161432486ab04b31c1c293876f034e15a20cbc00308da52fc342874b032e06443a3854b170e2c8c079825909ea355429383da84b30d5c28f419d8b8e53a2065c0c90a92152c6d08d4f0a9203242a580030dd24afc2198d9e8193152412c80bb0816032406584c3033a356a065c5490a8e148a064c5470a92102c0648d570816096406485490a8e1112064c5c304b206942b484f90d96102c06180bb0366000c342874f0e8e032c2eb86cf1176218c3fe844707823f8c9a090272ade37fc79e8ef90192290a223c6850906111c03584bd01c2004433886c30371032e12c840b257e032a2e1c259034a15a436581b708da000c2a284112b9e3d2a205c259034a11b4001840b098615a42a1c5270d4d102e12c840b09da12bc205825909da1aec3ae81b70a8a000cae781ad08da3d2c27944ed817606dc0d985450ede13b41c283b10a8e150c44c83c889db12f427584128817096405d81b300061d8c20884bd071219d427684c3081513b63b182590366104425e80030cea0e2420780bb035a11b4205959511321a8a205c6410a8e226445e42598b8609642b388af0816105441884188817000c12c84ed095a12cc466840b0e6e2152466c707000615143b78737035e13ca276c5c304b2159c00184ed07b222bc37488310b5a3b72418c3d9070e000c2a3864110624472457c46d0b861342276c7e5113213b22e1c4c308da000c2e186a68a3f147c466939a8b8722bc001846d04b252fc26188c10d0a1d3c0c8819b0e8e149c38c856926ce068408584ad083257bc2e188f708762e344798b2891ef295452288f381e6320a457c00308da0964a5f84c311e622bc293856926ce068408584ad083257bc2e18d6308762a7a457c4c3115d23ce2618719115f11b41d9c6a7000509662b3825907661f9420a86450c820e142a487fd113210cc51485948ffb152466b43b3870e096423680030a9252fc1d98469095a008c20c8ec90b4e117c66b43b3800611b412c8567297e15241d989ed0371159e32483b108310ece2b385c308320ec41d945c3800619042058ca708bf24541e383c51ecd0ece20c83b30b86159c22f83c71eee1ff42b281d71efa01ac23980391c891ff612c846d0ffa000a22fc419096609640018545115e370c7c1845f0edd22be20c84b30b8611b412c856700061514457876f08be3f6423b846f1cce3f8401c85650f4a4a140b1810288bf187c1c385a708bd22be0d387fd9e9615a22e1c46d09a2159e2a485470b8509662a485470ace09642e1c4c319f109662a4800319ae151412c87fd0b86573a3fec5490c8210cc6d745c38cea19dc33385490a9607ac6e38dbd01ba114ca6b88611b7e20147c242598a92000c66b86770b1611b426885c325b250d412c45c38a92170c17f830b254e32f22e1c0030d0a1d3c0c8819b0e8e4a5a2b3c54925021f943208cd708da000c2be85c30ffa15f41c985668ffb000c33a86770cce0f1c4578f6d1e3a1ff41f68df8915f15f475947fd8a92152ca268ea11eda3ddc76a80dd08a61ff403d41b9870e16b40dc48998b5a000a428c3c90ede1f9435f83d90b2904f609e80268f3f06b420684f688bf568c2ca4259886a292a0cec435157d032e2a68549019610cc69c80bb08762a62065c54d0a9235f46ac80bb086a2af2001c19d019615342a48547000635ec6ab82590fca111605d844484b3151c00180cb0a9215346bd8d570c822262070c413082a1d8c003c1b30979000e428819d0196001c22f86410712000c2a380e1115e20c412c40e18196001c070846d1bc9117e2a585470fca104c05d84ad156610d46a8400788be2144065819d0006151c4798261070a001c3f285b7035a28d438384f6800f21440ce80cb08be23cc13083b3070a038423680070006151c3af864109ee050409e879f13e2357401383930ace10ec84a806715351e7e219819d0ebe13dc09e814110a2190432280cb08be23cc13083b3070a038423680030a8e28c4013839326ca1e7a479c54b0a8e369c6a8870709ee06b421987e50c82369245ecec913e223e42208a309137152c2a38cf690ff104c20a875f1519215627784f10ebe3212428c0cb109f15342a38ce68bbf050c9e740e1819606742a6854b0a8e177c42780e11ae635a46c284550a5630d2070c0e1109e032c0ce80030a8e214c260885090a7283c6a38a110b6e1904a9d485180060674065884f0bbe151c268946f10a21f9420981ad070a13c42db852b1469214642780cb28de13440ce8007000615143ab875f0ed6190427794910922159a427c0cb0b2d177e06585490a8e117c67c45978a8e214222fc0cb0a9a151c6738003033a032c070854708be1f9420980bb070a16dc2a1c9f1086a23e222fc0030e2a13b212cc45f1d9103862a58547019606742a68d731aa203843f280bb086a2aca070c54b0a8e15346b986411179032e0ce854d0a9609642a184c50b2e13d40658d651a8610cc43c80e11b1d13d638c854d0a9635546bc8433086a36ac0708ab88197150c3c685971182) (q (ReplayFast.packedGroup 6 0x9ac04282a087bb0f743f24a0f846e27e62d18e3693e34b0c8c049ed81720a824f4c06b0076094a1cdc0bb0735270e30c8eb692bb57e434d92f6922b10ec9f5490f8d8e2e8a47ec711068d22f652e8a6e891b123445e47ff87ca23543ff48f78c3e13941f248f38bf6571246ac7f907fa0f82466c5850afa180a2d4c5a91d2d22f633a84e108d122ee10982a08e9b10dc6f546ab8af6162c35544dd856e0aac15981d10f06155c608843d11760d642f084dd0e9a0b8a45dc4c117a607242608cf118fa1584685888119761ee41819418915f0da40d381af06ba56941af48a386d23ac244dc553281522662be862890ff16b43164879812e096a438c11d0d8e4a9c17e8213064107d62d081f490cf075c04184170ed61924aa548638492318c150485583a6060a429c0392c011b4e3bc8819103622dc45195af0da5213e15b920a908f211c59f84211665211e20f8b34885f02b42174833854a02ac06647738ee64ec2418d459263e19923fec269010a2a023f4c4e308c51f9e8ea90928f4b3b34304474fa35a40ac1fb91be8e9746c415d474986420bea092c12503924b6a3a3c0dd2bf51b3e36792f3224d1b3e1f683f722311a7e3b1940305f51a5e30b83e48ce747e48fa83c523e1178e2fc85ff0b29170e8c9901d07ee4662223c58f088d16de18d8597998615c62b69031206e0fa481a456d8ada474c1f691d08adb0fdc72f45678b1e1604314455f8b1a15fc314451f8d7a0be227acef106da147ca668ed309ea09d45fb4545ab7202a22a1c01d001a040228fcef1299a13d476981eb06d60db428f8fcb1cfe08ac1398ba717f2094479a830315b9147e7788f51299a13d428f8ef1299a13d41b68ed304ee2fda291c36d17ed147e1b48df70a3e3ac4057451f81523c6c6fb8f8103d61d6c1b5876706da39a471e8f350de63e1c16e86cd191d141e3b581b70fc914162d2942a89eb07ac1458ed289db1ba49ba4483a50a041a22fc1c9039a2932222c63b0e91103e8f08fed02a64072205c40b081e3a847bf440f8aaa102c2a8840f25ce3ec2207c3e91f8d102e70b8e4d1f620fb47e343bf8b420efca7843db807e54b21ecc4370abd098e06d84790cd2114203bc07707b215b42b587e904c50f660f883d30fa215c43f3826287a7563c0f843b3a69e0314af4425d8a0a23420cdc50717b50646438886682831a7c34b859481930db4325876e81174cf433240038a961d1c0cd81910a9215343a780030d0a022c12e80c91ae2178c2618b311afe05044798b9682831534064808b0a9209742a58d71098612fc0a0800284b3171c1db40c984ba0ecc06484bf07b503261d983d904ba000c0648141a79a1a9a064c3b304ba022c001854507a61e2438387190ad24d9c1c381a109e619d403994bf0b5a1ce49a5882d0c2e12bc00f80830b2a050412c80c90c7e2e0c28e8e61029e38521e9c3b307b2097400185ad29721a8c3c786730cea0f4a1edc08b15450f6612e808b09862e221d9c25d0116000c2a6854b0a4a52fc1d984c30dd234dc71c845e87670974293852507650506045854d1a6a10d4550413d828204f216cc0371cd50976045884e81933d7c7a9847d1c81022e00180c90dca022c2d6872d0d49022e064808b0f121e3400186850cee097416c84bf0d4d0b663a7854903221d1c2a58da31b420f6406582d887b315242a5834906ae0d3c5ce925b1a61022e2a3825d0a9203243aa8757000619d42a58d9d000e355c2c5875b0a8a10d42198abb1b5a02ec3c587870fca1fe41f2808b26221e940e9853f07b2134212ec40b01921d4c3ab80030cea0b7c12e948f24920f6c37284d0881703243a98757000619d416f825d291e49241ed878d0f121a9a1edc57d00061a641ec878f29bd0f6600186990a8e125c1b08c7f1ea60fd47af425d8006124c12e42df88261e7c3f242618126096a12ec0c900061b942b184d0800f001c20c40c98006151c06482df07b6102c130857d04ba1114249885284bb000c20582df019215242a3840f0006102c249800304c2102c16f80c90a8e0974320884684bb19c433b85450a8e573c963836b03d6540c6dd8dbd1a5e347c19282dd1b8209746df426188160f6c16f80c90006151c24182610926283c44c8ec90b6e0f642ca86c309da159a130c389070e0e14130448388160b7c0648445800615242a3840f89263642205c2df0b2e0f6c2058855095a21fa205c3db05be102c0d6840f09da1d7425784f288170f641ed80030ace102c3398707088a111e2c08630888b06e4001440b8a8a000c1ed84450ace0b7c06485470372102c50744458cea13cc0d581af1066573a205c3db0a8a115427981ab035e20cc3b784b308310f6e44d82df80060b7c24983db0192152c46a83db0192152c2058aa9258a067495f440b8a9603241ed80c710f10f6e16f80030926032420585490986365459b80030d0a1d3c0c8819b0e8e0f6a205c4c305be150c00142df8192000c342874f0322066c3a3936705be12fc261840b148e0f6c556440b8ad2069416f8567098612fc0d381a10192000c342874f0a9215140c8819b0e8e102c9d0843513d210ec6a485ad0c822142205cb3707b6365216fc0c900061a143a785490322066c3a3854b05be2cec6c584c507b6368216fd36701920b7c00186850e9e06440cd87470a962aa452484c5156e) (ReplayFast.packedGroup 6 0xe1c1c48c34939b18dc4e64a8d8a520f2a505c351276127163268385070e031420d483b88f242c23c8c1cf1cdd1bde32084128a7b006c009949500d50f2e09c93a0876715fc2c6862c86770314933418f938a0aec50541239dbe1bdc1b6833b128e0ecc091878b0ede14f41e541238dee063c19d894700e24d1c86795e916261ffc3c3938d03a6048c9598ab08247016437b833b128e01c419e883b268e49ac037803b007a57a43ff935702460c84953832d0f220a0c438c36f1ff11e467fd911307ee44321d9c5cf163e4f9c935930282471bdc19d89471dbe01640919303077615e42c185cf2bce379c31841238246063c95986f7067a49ac19d8947076620eca4e94650ffe174c1c2827f05023dac17f92a7065a0b2c4ae933920923c8482341238dee49ac19e812325d621c2091c33b128e1bdc93595e90ffe063c41d833d254e4d5c1968ba904fe048a29ec947107618843c8418f8dee0cec4a3883b06da3b7c02c818f0c32292c3c5876f0f224c0c50a853d07751e464a3883b293a0e143c8483ba5560ecc14f47918ba651949d3826e831f1bdc19d89471dbe063c2c185cf0ba6579c29ecde71d99063e37b833d27ce4c0c1fe926b0c322c7c08e946504de063c37b833b27ce1ffc1fe861928ca09bc0fb8791047208f441d853d1ff120ee3c8823d04720cec37b93e707fa1864a32826f03ee251c9f387ff260649aca4e8059070a01c4037932d007a4e9c1a182e7220e0fdc8814791a67207dc02c883b0f2201bc01e912907ee448241dc7ff267207dc3c890048fff016440447918dee4f9c981926b163e0ff430c833d28ca09bc08e8791031f0cb40c74791846e08e437b93e707fa1864981926b067a0ceca32826f267214f430c826f070a4a9c1649393151a00f452b453da7ce4c0c9758947293a01641c295cd10124cb49d383428a234a0ca654505861e0d6226ec34f0a210f2e9a38070867b37f49818e388677141437b8059166a01c46fe926b0dee0cec975887106760bfcaf480591dbe1bdc6fe958924d60ff458f8809286a01bc01c9465166e0f2c1b686ef0ede18841379405067a50245eb8ad117b22c8c26e433bab120eccaf48dfd24d61bdc1b687910fca01641c28edf07fa2c7c404943500de00f401c955d28ca174c256862f254e079429e84d10ffe0b2c19d8be315361dba3ffc2d712ee1ffa3c8cdfd24d64a9caf48059070a3b7c37b81e5076656241fe8b1f101250d4037803d007255742e9836d03420ce455d883b05ae3edc2c5857d0c5214f4268879109452cde02c960496674c0c7f482a095772aec95044eb8ede13ac59947e18e621f824aec5ad15791e46398879087970adc1e547e18e4e1dba29ec78512ba57c21e5c6f7166e57a4ac483b300e23b7c9358b1f1bfa047402c880900de00e401e84ad079613049ab83fd06da14f40dd8abb067a1f8428f453da86a074c59f851f05fe1bac377876f258e1c2429e8cff167641dc11c8fda967f0cec3b787850c5d2cee6cd85d917352a6e350873109450f2e59b8dfd24d61bdc4388b3724d60b9caf4807100b22024a1a806f007a0e7459d8b431ac636c40e58a9b0f062cfc5a283ca967f358c11c9103078e441a59dcb3724d60b9caf4807100b22024a1a806f007a2cfc59d830f168a08e4526ca4d22052d1681d83f723b12cfe6ae8b3f0bce0c3452bca5723b12cee3be839d03a22cec66d4b378dee016459ad3031fd20a8405c80708def1bdc0384b33abba11a2589cb350cc9214658f82fa8def2d14a32944b269e214458987170dee155c02c806f0076202459b938d14be19940e987550f0e1d24463831f0fba2cca5c0c7871d992d169a7885100b22cdc1dd85790b0629245894b1f8b9e1b1ca7446f780b2550c4048b3710a24d3c1c28b1f17020eec2bc8585168a1bda5c0d4350def1bdc7bd4b1f80b220245c09435163d2e065c08b1e97071ca47664b8180b20eec2c2857910a2550c59b934f070a2d16589878f01152cf691090c108ee491259dc5e707952cde4288b358b8e4ce2599cafd118e2ac41538b31969a17646024b2f8f0a1bcc34e84c8965b51944164a4b8b9e1aeca744a43948643645254b2ba8ca0f8a594c05928d9214676f8059070a301c3c589470cca49b42e3949729d202ec1cd861710125194aa180d5034e21441f24a7d855e29f2592c4eb09452c8e5eb8bd915a2519c5a349478c8255024a1c9470556250a590c6130c2a1dba589cb13180d0c2e087830b28f12c7e37b8bb69543168c5504b1394ce1c5c4f644d98c86291a0c6c18d09b12afe14a941b1ed52af698985950c320a7a55dc2ef2b6d2ae6a0e81d30376035404d9272956f184c30c938695671404a7e4ab1976e2d142ec8bbc955f2abc5c083571a652abe1a68ba495574c0c6258aaa955b15eca8e46558d6a044432a93ca95574a2414e4aa999820c0c58943dd817e0f72551c6950d361652550c03515412a2e67f843915152a869ec839095370c345fa4a9998e20acca674a9786ae532a39dc73b2b952a360f38059070a00dc6e64a818d7a0bf2537c78b0115285630c8a1494bb297486a82332241297611c822b2289296605d80b507c5295e8f583f7207529367fc83f7220d292e52190d104664422524c7170c62291e3c38664948708e489e4a31a53e029a514c755143b1d8c3324a159ed6))) (q (ReplayFast.packedGroup 6 0x26ac26b8789033200840098385070e4f34070856926ce0694050841502ae24d449988db0a060f44211923882af0664285815711ea27f4049842320d1055e1a6850b079616442bf858d0b0e055c0c78917064e244a0c7c77d06220e02070c18f01c213e426b93cd13561c042a483cb03320e141c3838904aa27143be819b127628140ab83d109be288451588130d6248bc91b84051121066e1e582550efa27141b6818f09f2135c9e689ab0a9e06642c88b370c861cf47a587e1033624cc46d8925084602b4a0b419b864600842c6826f07961df44e285910b0e070c1a6815703361b2440e8d1105fe0c3c3a089410526237212ac0e109f2135c9e689ab04aa263c4948b3b130e137c43b87c91606252a12ac0e109f2135c9e689ab0796095449d892f167624cc31d877d14a109560c780e109f226ac1e581c3069a095459d815704c227fc422841d13d509863be81310e02152435888d110ee204c40f881111220ddc146832a82af0d340e183cb0efa04c41c28389057624841ba881d0f8e204c0ab84df01e6244a12ac34d0efa04c41c2838704aa332c5028845083a27da12ac8ff11c209820c7c0e109f2135c9e689ab0332284c49a8b3b13fa137c43b87c916062582070c4f913560f2c0cc8385070e1de4070818f04aa18d431b841313f9063e1e58199070a0e240c742558e0215241c28387111a294444f89fd138a332c4c4891511e903861e5877909f2135c9e689ab0e0215241c2838707120954497868511222944409893311a2038449b4685870a0e1c31a8637082624ca15bd04f0d0a419a12ac3cb0ca213e44d581310e0206642c881c3069a1f0439e8f4b0336203c40e832b271e344412a82b9056e238417f830511ba1d04473419b869a1c041c1838903351f061c2838719960d340e184f913560f2c421808f1cda1f043e1886f102e137c4688d11060a2e6a421c4d703ae0d341e5877909f226ac380854f033216441c183890e7a3d2c4219399103a066e3e38813268a066c078847923f5210e1c383851996194427c858d0b0e0aac52f80d5295606dc05c87e1130e1abc31b8a508ef71124553418f8d621acc0c7467f870a0e2435886b314350f2e1e584d7833213421e5c199142e135c1e58b3b140e066450b8591004a15fc1c18013070a0e1c1c4867f145a2cd454686a32642327490d8479020642b233fc3cb1676281c1c1838707a2327490943cb8332285c2c880210706004c1c48a3707962cfc51c93cd127a19fc48080a10876024c833904f1e961a1623a906c8cff2cfc51c8b35145a28dc0cc8a1707060e141c38ccb140e10841e8921309af0e344fd43cb946e066450b80210026157c3c48b35279a4d9c516893d014224042818093087641a2193c387071219fa185c7890a624d9a0ccc35907960e145ca83870712038415d89d1135e1dec34286ff0afe161c62a81990bae1824255830b2ac2220443e88b7108656d44e389c126d6262c05c886286171dec48d890d09fa156444088b7064d06664e88385172a0e1c1c480e10332315415d89af0afe16341c18385149246844884199870a0e245ca82bb13a226bc1e5838724660384255894f0ef61bfc0cc95610ab213f448d41998ef6151c37f83870712220443e87b91222066448d8ba5123a244c2f08637248648ec26b888c83331bfc1c3830b138e272c0cc89c092232444a3989be8957006c009806a833310dcab0887d108652241e893a9092648ec0cc84ab24792e5626789d18796528400d801303ae01aa476c43911d9253e44e89e713ed2276212843d1409205629b84a28f7f0e141c38b948d0b1a1448446ff8a562a6a342c7bf00260094080892d0d6204440df889d2b0e0f2c1c183890f1214c42518685133a1bfc9b388e48dff1bfc4d089c5167625ec4d982ad102922761e5889d135e253c3428c9f0efa4a5a44ec385070e10e444e88e48f7f0f2c4848c9f0f7e4f344d789d1087223924e8d3cd135e0e141c3889d999642ea3dfc3cb0a6e1efc9e689ae8f7f04441c183890ef6072c44e95330d0a1efa4c9c531099d253e012838300260e249e6853118e920563bc88148fbb0e141c486b113a10f2e1e589ba89ff1f745d143cb8b2215fc3528c9f129e0d6448481c91fa6206440e87b9110a0f2c4d784ff125a12fc4c989a689ff0e0c1c48533094612fc0788bcb134d0f2e5ee84ff0bb226ac1e5892c979704447ae4ba58b2215fc2c68587070a0e2435886b3122e0aec4864ba3a2a643b413d901a8abb072c2ae4b9f861e17621e5c52d0795287e1c283890d621acc50f46ff838e0c4437f4b9d8afe16343184b9b870a0e244e082bb13fd274635989d093170e141c4897d0576262a497c38507121ac4359892e9437286c15d89c693cf0e141c3842b1996279a5cbc3e923112e5605d841a819f1ddc067465d8f020aac32e4b9389ee289a5c7cb3b0c512e2e215863726d1067e049819e84b70ac4048825a836306c43b74b89932e0aec4d34b878b465642402c59f0cd61d1c40288b11db12d1635e82f6952f152c2a484528a232a5c2884077805a01da5a1c5a303e116fe2df947493a3274415d8a229097290c4254b3f8e2a157a59dc385070e1bda59bc643219d2cd62938a9a93df0e1c1c489d30bbe27ba591c1450a7d287e4e482bb143d2aee1e889fc925f24bc15d89369537) (q (ReplayFast.packedGroup 6 0x40c49684ab051a267400d83831342109ca1f40219212155c084801b0efe00841c2838927ca55640888b88841f167c1c841098212006c10789f28213006c21e8441021223ea107c9e711d9006e4d9801b002601ac193832b048a4d1c1c292c501420d44261820f133a10744d0420f933a083c4cb897b134211144d3435198aa0d444d74327864e0caa1a8c909041e00843c19559132d083e050820f062a0caa148c7830521083e107832b8036004c037420f864e24741c28389057612ac5108111039200840508385070e0e2409389f70f6a21941078a33098a0a34502839f2a36477c3a18a2b27aa177c5468b35155d083e0108385070e083cad84327814218040108383070a30e44ce430fa4a21f9a149c6b50ef5083e665889c833702b4a084021804224220c5c78b0c021bca084c385070e109c21e8ccb14050086009801b00de12ac17f81c906060424010858d07060e141378293064e066c2eb824928ba0c3c0c589f7146627844c7834b04ae0a8c8fb91590782455a0c5d45d03920acc0c58981130626341a5843d23ed062e0508387071218e410789df1392062c07086f50e0206ac5c9420f8566072410789d313ce0d2c8fb430f8b22009400d857f004216342c3801312b225b44b8894b087a1e0c31c8561114e19720cdc19b0abe028426080210b1a09bc1878b2f0ec64e1a193c293021200842c6826f0026006c03784ab05fe0284181937f0c022e740cd830f8142130437f8b2f0d7a26f44a9897d13924e0c4e3419b870a0e240cd84c88527004c00d806f09560bfc050857f0b1a1e341d98601292a03ec3b18d050de50986af884c884bb43dc9c291a483370aec4cb41998ebe1cfa0c7c7a71041042618189970212239414689a1070a0e2415d899d134e0e241c385df025b0e7c4d58385070e0f4420e922c8213031c25540e18d7a0bea050cb9d0766038459d8c550142038409681990b220e1c1c4818f02120fdc0cd90611e9611d4832419b86a20282084c3870706063c1c49215279a028409681990b2200940098f4b243211e408490aa831f03849e680a1025a06642c880250706004c1c483e907da0d448288f4b20ae11e40818ff08143063c07083b300420e0c0098387242e135c9e694950142418c1f49052831f04b427c850f0a060c9c54d8a2681c3038409681990b2215fc0cd86a9031d066e1c183870712484c23a9236831f0e1c91e40e1825a03841e581990b2215fc1c183870712135c0c784d30bbe2cd435189e30d120c3c910418f89ae0ecc59d812d079606642c8857f031e1a8c0cd868904ba00840098261292a1794050426187060e242a08179167909761c1826104b9066e51783d11411063e07083b309ae2cec0cd812d033216440c7853506a20cac7a583d112720a4c4b443518a6a453a195c3b3167614d4499812d033216447a5895f0527025c12e419b93b60f444eb418f87665254193812d03320094010838300261794050819b031e1ce4084829308ea20ea0c7c3b30e121e3c0c7873e864f0ecc27c853c861f0e344f74293a4520fc4838428d870e0e14665426187e2488212ec38307120ada12ad1e52071066e1c18387071248fc91183f120dd063e0cc85910afe1aa20adc75d0e7d055e097850b06a621e2070c0e1025b06644d240e181c209841e5815b135d03861e580e1025a09840ab892d151a066c28d86890ee21bf435886b3031d066e28d877107fe232445b8fd70da1055e12e819b070a0e2415d82610a360f2c34487710dfa04b42c8857f03320384351828d151a24dc2a58255111a18d41c18385070e104c499815726410a361c2838905760664263425d833609841e5812d125e2a340ad8a1e831f19fc098825d031e4e8a12ec57f0b1a0f445c78b9a83370e141c482bb04c20f2c070855f1676066c4d542558ee209520cdc51b0d121dc40cd89ff09be21bc12ac8c307fd066e28d86fd04ba063e43788c30e35056e37e81d109b904b613083510dfa03840a28199025a15040c785910afe1a8c1e580210026056c506819b04aa0a340508e6d292a1f1c50988cb0ee50a361c3855f20c62cec55d42558126157ca4a88f4833709841a883cb0ee2066450881c516ed056e3b88383070e0e243449241249648a438e83f108ee056c465412d825a1bf4130418f8a42147450c412d89ae03841e58199070e0e240cd818f0eba1d8c27b84ef09f204b41a682552659066e1c383890ea6158c277418f89ae0e1c1c4818f274213dc3af812d09f20d3407083cb0332066c12ac08f04aa09843b88e6d0f8e232c38e87730d12284a130c0e11375095604787bf166e1df40e18e6d0e3e1f1c3ee8a09132a153431d8890833706641c2838914be5052096c1450b2215fc0cc80e10d460f2c010838300260e141c380a10abe2cec09688f5120623c4344905d26420fc41fb923c825b03842af8b3b012613e409685910afe066407086a307960d34a4c87c71196066c50c87711415066e1c38383070a0e243908a09084641748338475209d063e26b81a10ad200840098145031e02840d785510b2215fc0cc80e10d460e0c274876f2bc61c5c3a7418f870a0e240d584bd035e06b426b855101c20f2c2bf858d0c52525473884f909d2023c3b786350efa070c73694830f8e1f74511854b112103860708b3509ad055e1c6893081c3) (ReplayFast.packedGroup 6 0x14762c5857d0c59142672685090a3a3ea475083f91c0d161e2d7862c8a3b3dbc1fa8fa88a130fbc1f983eb1ee63a8470540198032340a272c00b2aa1113e334866b1ef238c478f43cf992a145464d42c188d219d4381873e8553139459242a5821e161a12dc52726cd07063ba82c0833f0d3ca7e4159991a322c5fc8c8916c60acc9a4412b8a2a4dea056c1c90efa569a04fc9e900e1024601b9341004e034c5df402181b611dc227401f8a2a142467c401996ea143467c4011803e08a400c801100d9007e471819f013e07044dc85570032007c2c7858901221e043be878313620d644d68641279a0d74056802107c902464a68557069207a40f3947b103a1f1c152892b06ba024401095c9135204ac0d0815904b626b427c87890ad10a964a6840f0156155c1a493cd135a10e49fb41c18552103a0cfc19f11c625140e0843513350706008858124f2027c0e0864101f646944cd8359071a268c3b885570692103c15288d7135a024c986892a8383070421d89b0838307044d842a588721472143c7530f0e164a0ffc10f0f79073e39c8556819b073c06640ad8826130c1de409f813e02b4211843513c902b6477809f083a23aa04fc40f11c602b404f41c1881e02b615686390aae0d24a42409f881e238c05581ff0382027c2ab8349015a0a1c491878327ed0a1e0e785570692103c1e78287054a0244419863310361fba1e7c5570692103c28082a926f902b62ab8349140225ac4ee8021015a2892143c9550042259a0ffc1c10aae0c8c1ae41c1833e027c2ab83490382480c47c41c18aae103c14381c1146a28041ad89dd12d6095c3fb81ff079e1fd468d880d276e289228ec51526f90a1e2ab8349081e1ddca3d881d0f5220820e0c5570692480a0cfc40f0552238a04fc9b10f46070400f8011013e1eac3c7855703d2163c0f387290e7a0f8c2b48719037a06841a3819f081e147446c88ef050e23a228ec5570692103c0f38095202e095c4ea80ad13b1067e20788df1246259c055851d033d1eae00f8011013e103c0f181e70cfa0aa446f41c18f46238c207892b038226e42ab834906c2008415489a90a1a384a3d1d3cd088d1d160d781a72ad1188e0308fe4839b0234311826c815b02b415881cd012a4fdc1e880cd0e8a503c3d145f38186009a07bc807056202e453140018002001407b445181b6114219bc33706c117c63b187570de5028630080a0838f071c3d590be8ad717cc2b585f08527172ca7b419183220a4a009c01314dd23860098abc91bb004c55c48db80262572468c0131545232e00993b29193004c47948538026214a2f1c0130bc50506009814085b3004c16c43c980260f223d0c0130f4104f6009813c8117004c04548c78026432a462c013283d230e009952a832b004c0ca48b7802656fa457c0132b89229e00995f88ed3004c3b4489f802638fa44ec013284522460098d22911b004c764487d8026302a43cc013210121de009949290df004ca46486580264c4a431c013274d210e00993929077004c666481780264d32409c013267920460098ad2901f004c46247e980264bda3eec01325c50626009818883f7004c0fd47c9802649ca08dc01302351ab600986ac804f004c01345958026165233ec67d04e64e2233ed0e704ee400a271d28911aa2facaeb446b8cfa138c23547bd83921ef23e1c31f118e13fa3e0c75f0cc906c60d781b08f7f07a40f28a808cff071433f45218a42250a3dad4b3115d1e9e2ce8dd2840b00d4102460d96de18322adc1cb0ab5177e22b85de8b274c2c2ab42cd8b260b321c1c13b07051dee01a8b428ef319f43f441f5805a07d23b9c59d2c0d117e0e8845e8e9f07349cb4743927e103a390c08128090f7632283dc8007000c72a471f80063c0a38ec0031ee11c6e0018fc88e27000c7e2471180063af2380c0031e511bfe0018f408dfb000c76d46f580063a4a372c0031c111b560018fa68da3000c7df46b580063f3a344c0031f211a160098289081e450a004c549001119fe3ba8b768cbb164c6294629a94a1f3a306c61d16cd156e287855a8bbf16149784591a22e2d022c6c7710da9161e188957e859b1b04166455f860651f22abc40f03ce155c2af8587129904c6098860c8b0f13a4a06457f81761f922b0d00d04f23fda2afc1e903ce111c83c89988aaf07a40f3844720f226641a5894c8a7b242c48f4521854e103a28ec1e903ca14844a8890f0a39148608789048a3b258c088890482870aac0a1451b8606543a274c2a3081d137e0018f5889bb4604192915c89af57241ae44ab921e13320c8c19111a1103e4bc840583ca079c95583fe833f152409781c1033d0ffe2c785810c590f2e7fd827721bd0ece139828120210e26383873e828710dc9c84021828600821c3c01301760dac08e86c71c463e5c691807f01a90e160ea85330301063e0c7948687070b241a343818b9209249974377895a37f2183c0330b3e0c1a1a8c343067e18846fd432b8db21b943b743278c861a7a146c03d00d905460a89545236a0fa48d44151a36646ec1f791a4825b004c38687112be504262078b168143190407a4025a08648140a890a0804307a40f38713068d006e08e86c72b09004e4848021135e267425580a109860a3400d8013151a268409689a68037028426289a48027009405084c50026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d4aa580910fba081a48ec8fb121609cc1d98ea122ce544c174866112fe24441e09168922f3d941f4916a91f7242c13983b3123623ec2ab916f1d42459c4bf83c72ae224743c580fb2bda245a48ed57104e60ecc75091670e2e19943c784d108da27e248dc90b1236437c13b8ffb2226201c750910d0782048c887486390c60d1248dc90b04e60ecc4bf88071d42459c1e0812322d1245e31f863d116e18c248ac5a50132180a489c3a5044d244601b949700fa028a486c67b0145242e1b788f892131e2c3848627115e06ec183863f116d240e2ab875f00f2204c6348a3e920316b431843518aae17dc2d2866307aa1652164c557004e089c09d82c906a123e647c827f04ea0a0c86e944d1ff123fe071802691f723e411b8231047a434c0ed911491f34404139828122c6513481748f5ab523072455c3c9115523ce5708add15ca2b9c2228aea91e31ca42aa48efa1ee4094142919891db2c641808425197123ae073811e87a716841e946578556195a474c0e105f6171430148e7a20a44e4115918691cb3f2ca2584fe91c716849b948dda1e6456413d902091af441c8c5822b2275234e118823721ad19f69e3808f0cfa43dc13d915c919f153c16a488baa62222a455c61f07cd04b61b4812d0375225e6108b4f18362e7c5d4488ba4aa336a441c13f10f704ec01348738b4a537a41dd01f234a0fb48d14837aa824682419d2fd068120aeab092d12b5920963e793c080bf017c02d81b48c8b06b497292630c8a1062411c5990902390a40dc66900411ff619c81b48fd3120443d9307041d057e0af81b48fc3127ca6947df8fbe1f84862847b215d1f86237847121691f7e86190c88f9b17241c0866310c6165436081ba8f8f1ca431847b3811206d23d5c3e307c2187c27946238ec6173c2bf83ba80130024311409180120242149c00905250cae004832a8f47002455f479380122c82275c00909d51dd600487e08ee3002446e476f801233aa3b2c009251d1d6600487fc81930024064471980123882241c00909051a460048fa28d1f0024aed467f8012524233dc009177d19e600495dc8c1f0024ae745e98012494a2edc0092bed163e00492f4816f002405b455580124af22a9c0091bcd154600487de8a9f002433d453980125142284c00928bd113e00494708817002441d43d5801233721e6c0090f990e9e00488ce874b0024995421f8012087a1cfc0090fd10e46004929c860f002495242e180124b2a163c009250906ee004876e836b00240dd41a9a502510a03ac0090c460eea015c5850cf20bf471193788013002403a83f7035100260158f1911c601d40048e3b035100ae0d480750aa2155472483e91c0d00267268075001206a401583e91f7500ae38c802a801306a403a81b507d2393400487a2836b01d41cf854f0aa619a47009352801301d42cf839f006612041c88827112620ac3d988230ff600ac2eb81b50a9e154c2a8866b112e0364183887b058e4d4c34882e1037e1dc4004929b0cfe3672015c0751bde166c01581b504520e7c01981a907ee0fa458a8391104a1e5c7268e0726be0f347d08efe836b0e7c03a803303521424205854f0aa20e940da8def0b360fdc1c883e91cca11b424085391e321cdc7dd41b5836a0e7c1d343a5836a0e7c41287971c221b2c1d28def074f0f3412783a6879b06a403a83e90aa215547248e8e874b0e9403a43a78352153c2aa8be6874b00ac98b41b5836a0e7e2aa85531c7206a403a83c10aa20fa47248f8e836b15542a885090816392403a81a913f211b424083e91d163eea0d4c8e3035206d472b41a983523f2c74a87ab1e8608dc78241b58a12102c43984851f82036c2368075006606a47e58e950e323f441df8715036906a603a81a91d1237ba0dac0750b461424205854f0aa22c8c71741a99c22206c365850908161d642a785530eca06a437984c908da1254242839f1cae01d41c581b50eca00cc1d293530cd23d1c2c78ad5141e0bec2ed8774874b01d41c581b50eca3d3c2c78ad5141e0bec2ed8ea8873f01d4114824f13f23a6c71493e31d5106a617f86cb00ea1424205854f0aa61324378846d092a37bc0d4802b0b3600cc1c888250f2e17a42a7855319aa33644698b0c83b7015c12493ae80eb01d42848f17081501d60ed80750aaa33442a883d119ad076e7268f6e80eb3b7c7b480751bde0f147b940758a12102c2a785530992125472384851ef2036c23684cf0d963b7c7b4883310363e2c22785510aaa1eac7e583cd1d060e941cf83a703b616840188ce50d1e22ac44587930c1e01d41ea87c6879b206c7c58f39106e3b7c7b483cd11ad20de3ac87651eaa37ba1e6c5550aa6338c21285d7079a20dc441936291c714247cd840a91b353f460d458f8aa6154478a88d90cd619a42c748978b3e2c7232fc66b05ba4f7c44b865e9037153c2a9881b0991237e2c286a891b33bd49608f1491af153c2a9855519ce0e7c67b483386f60df47b4482198ae16fa40dc5090926102a406c00b26611c66284871908151fde24a81068e33124c38c47f585ba1d1a3f7c03902011f1e1f38f6e8f57153c2a986f1099d1ea62d095108eeb19a433587751d351e8e2a985511e4a394c7d647759c6239e22c7c58f1dd11c6637493328c671bc419040cd910618cc0664593855647ba2c7ce531e15) (ReplayFast.packedGroup 6 0x9d41e581591ff618643458925221924e6a63910c924b16bc31684d90c611a2e1fb911287670e2c94490988593047c0da427f8abe2a4213ac1590aae0ecc30c868b0c8609fc4e182c90b4a198c4929293035a09d207bc2af01ed24962d289c30c8618641b685570f99247e2d68d0485930ecc13f81590d160b249a3942e85931a2c0ac86430cca0ecc13f89c306da0a54164480f9596247a164c0810aae00dc02b9441014e034c462877124b623ac284427f82b21a2c32183b30c320a0413f8557101e4d1caf392932606402413281ad045624942d2866306a20f542ca85c50b8e4b1c1f082c905622992492c27f0502203c345815907661864af3826509b2410c555893b0c61203e0ac868b076618641b68557124a16942e485950c62203c18386c1070124a62d2861904921f34a32826e924b1a2c0ac827f0502411c1d9861909b2410c49e8245205e24a449c8924927b09fc140904302b21a2c26c83b30c32048ca2b8631251224ee2d7904107d240f249cc0350472194431885ad20921b343d393fd0ad523ee1588a628d170ecc30c815911f602e43458934926f24dc315468b8d160ecc0ac88fb127218bc04089c306da155c069889f0d5a1e8c073907a9273015c404468b87661864a61868a926f0db414b85c912391a2e0ac88fb01720ecc30c893504fe0a04823815911f602e449b82170b3a08e4140827f0aae019c12294c5205e40f401a862f0e2a147446d90490d9a1e9c9c287d7207e224c34586930cd21204822912b1fdd24de13f8281024640fcab983c3124924d65d982a0925b0acc5ec491fa40a0fbc90048fb876650bc47d491d8c06246e457839e91f70ecc30c94c307661864140827f11f609fc140904724560f1c82149038e5a183a47dc58720790ece139827f02b20ff41d98ea122ce3d948b583e922d9224655b862c8bdb0f3c918929e879f010c051427587aa16542e285530c6105661e788fb02b217b4a268ea112fe24b444882751205218e2ab88629207094409188070782438a448c8fb0bda5134750892d079e25fc0ac82510246247440345ed8bda0f3c47d83cb2896224448b94648bdb0f3c0ac825117910f3e481944d123625fc47d8ea1125a023c0268159079e09d487486530b360f1cab888070452091486685bd0bda22543ca891f258a438c7b283ab21c9247e40380652ae200dc06880d3289a155c4a386650ea624c4a1283bb077a2df403e88c4879f240ca26891b12fe23ec750892d02b20bfc88a90df078e55c44038245123e434c4a3828b0cca1e1c3c783cf126753f464a49318af2160c2c280131491240e48d88fb124623ec1e589030506512c04280d52006074c497835305462d92497c3c7298e3ff2481c8fb0796512c006890287970f2c13a82831fe9246e17488fb12365134750897f125a0f1c88a827521d124b6886827521c1246e47d891b124744541419004923723ec48d82750506100c7fa491b91f6444c1e383c5221a010488748fb91f60564128827f11f6246c496944d04e63a848b38ed11792201c4bf83c1124524b62d2827f0766512c30c8891001a005403789170c59246e47d815904a20ad248bc6612896186450a808906a123ee47d944d122e23ec139827f02b225fc8b78ea122ce0f1c40395711da2155c03380d100ca0fa48b58f6526da02843b8831a922f23ec139827f05d25134750897f22de0f1c8b3490b8fca496247dc27f0502411c1d9944b001a23ec0e69041208605644858245201216f448b839b125a3e8448d88950f0e1e5433283ab128e40fa496c27f0502410c494c3c7124b531c81e491b8b7a09fc1d98281039a41047d088950f2a0eac81f8ecd27cd245e11c827f05020eccab883c7207a16bc1c994bb1e8a11b4243849920921c548228fef00620efa485c27f08060eca47ccecd044d05660ac944d02b223e4a25800d1216240e7fd81cd298a426247cc159289a0564a258619001a0054044826b11f201bc48189118cc20d42481c15911f2169445f48f982b2242c140861904d6512c0448015001a23e482388fb04a62444ab889032ae203ec1c3c2a3070d244648581592896003400a904711f6094c30c826b2086155c1e383c5207a40fc2d785d31bfa53d42ca925d254d23ee0918807207e0f0ca62903c912317242ab944b0c32169400a808904d6165492e870d068509a601b805704d1100ea18944a8593410481f8403208509a66fd80810b060b241344159922223ec48590df04ee3fec750910d1cfa246c47c9113122e076c869828b02b218041c383c11242443a1c3cafb062232620acc90b11f6437c48b81db21a60a2c13b8ffb1222444c48d806501a2034c01b8ea1221a39f447c85572ae20f0488794970b8e0674ab6954b1f2e0e1cae384c309821f74448815905ba43fa48bc8fb1216437c13b8ffb1222444c0698ea1221a246c88a8253078e55c448f89171bf9247e96283e91eca444248bd5e9070e53d2488c8fb1216437c13b8ffb122e3a84886951305d219848898911123b0f04887491791f6242c86f82771ff600dc48d8d2504a523ee48e890b04e60ecc47d891b00ca25fc48b891e924724848b449179d42459c7688921258a245a490c66301a600dca4b819d096a12cc1cd8f970f26498c9b6491f81a2034c01b8ea122ce3b442ab9571078245a4a4b85c7033a)) (q (ReplayFast.packedGroup 6 0x1f0633295ed12e91d4e47d8b8307751cae1b3835d1086189434585528bd31e1c1b345418ea61f0228dc00907790ac601495c2855f074c0c0428d874a17a213ac04106920acc1518cad0a363232036c4910a8101a63958274805300a415782b125564dfc0348643027601b401b828d024612e40ac421f8f0e2654394821e932b190c144840f06da263e31287870c4e1ca44c6c68b037526261af82cb106504ee00a813a92fb1e142ed42b185621364157c029055d24b61039480855f0abc49642b1855e00a4020897106ce0d7c132862f1d9a089401482b0844b0a24207836d0172074c9a381b500be08943e4809d14bd25b63218289081e0db43c588af03750ac61588a6092d70e9411247bb8f764382386cfff04ee438a11fc47d0fbd01e63ef8481228d00a611f80292556084c10b8e5d00f24cd402d937f268213fcafa8cc2866757d418d42e58c2a099e3868594805308fc26c80288277002c09d418b91361b0c2ca4029a86e01041af832d047e190c014929304a606cc4a98664805301041af83350666099c196836712d608fc11482170426085472e934100d600f44b6846d0c6216b401486cb0316292c17282b10f6f29041818a82805316b410a934100d600e41c2803d0052133c93a87f9042608fc32192812bd21eda4b6c6432b76190c1b685509047162c13747b7845219943c787b72892317485b895711c60a043ec904f20b241ac41488228f6f01041a482b10f6d25ae05c823f00820d9c0e9806706be099c132896d166e57d426742e585ca25f2130c26109a1254e3aa878b1b0d12be3e284a3095e133a497c33506bd248e4bc81ba8f6f291454f82a5151d1cd633c84a280f300ec120829d00f249da360c8d10be109fe1e487b684eb1cd40dd423f84fe010476285b10512103c1b6930f24ee003c360823f04ea1d0414f81ad034a210c95a8180847f1b0413f85b1047e248a47dc2930775210e1ae83670e66233cae446c184fe16c445f468b8d8a1b042ca46238c3e06ea1e5c96d099d0a562c586c884ff531c1e5827f1086094c10a8213042e25ac14a934113110a56144840f04ea186414a93f30d1601ac47d803905ca0cf425684c112a512e633e84b904e60a0480c83c7202512e62c8897e87970a24207884304ea0104317896b04a6085c109806706da09fc55b892f0b5e02e434587332be237f41e588fb05c90f2e9c38289081e034c94f89c30766029a172c2e5050240ca172d10322120f0c882427f9086094c109820107962a6413f82e487970f2c0208289081e210c13a938712e2094c10a821312d618bc39487330e7a330c1b681bb270e30e419e86230972042c3fc498ba0b2413c1e1906a9087210c4ad498991f613fa4c3ca150539260e30c8594908709144214981803a047a4bfd0e904ee40124bec97d050227e4818497da206442c7fc91a721f925ee21b8a8884ff01041a482b1056609fa4bcc4b7099d25b6144840f06da09bc08d896c8a7314e40b68161059125c619980891ed525b619981b492d70acc66d480ba522202a4b4c7290e6606ea4b3c31b12c31b8437781ba92bf5194136495d956e18c2020d4370081255691882a092a71f9c539494faade133a4a5c7930c6125161518af9191e0c0c58349438546324a339c67323fe481c1e191fc913f37d407c43458aae227c1a24941977245ea49fc6310e06165222cc459272924f645786f29277025c04a8a5490d721ac81b4939a38e47241f491ca926b1e4c3ba863084eb192c13a492f923618aa47dc2b315510b9615982e485e308040f5854f05e21e4c2ca480f9596203c8fa4159855e23ea09dc017118d01060208159027655d4492d3471085248e918829c91d706b40d28182827701040ac813b0c864a7ca16937f01a60a0a09dc04102b24ddc94f813b28591e8e3ae87530de504ee94f8037118e0db4069938713861e8c09d80e720f618ba46dc35506a62e42438c17302ce06d2421c0b9156e24d21e5cab70b0d0ece05c836d013a04dc60f85091086017c08d88ea8507190c94f8037118e0db42ab89c30f4604ec3e480e707020d0c3a9866484eb1d8c3ab80790e2e184ca3f88d10de501060208275079605641b6855707660a0c3218929268d0a0e1418275076601040ac80b91ce20f2c2ab89372606222a141c27522260a0c80143b38082056405c80d503a609d449183b31ff6400c32988db10e213648e148db925e400a438c35317190ece13a828322260fdc49c435180b257a459940f786a60d545a5404180820ecc141827501ee53747fe40f784ea0ecc141900300820f2c30c815906da155c438864312520a8450a9303035a525c1a88fff078203da438c557126e4c0c915949707823ffa345c36d0d15010613a83b3050640148018871078e0f147fe80411ffd21c613a83b305060f2c30c8159124a3ff413a83cb02b20ecc141887128ae400c1f488da90e305642ab887126064f9c498922a90e309d41d982830246091443848dba5124002345c5ad11b6240c31543b384ea1a2c0ac93031ff60f2c1d989388d1709d41e5815906da155c14b868b125224de2d28619126d1a2e13a91150d1609d488983c700ae48d4886468b84ea0f2c30c868b0b4a155c2e4859502b20db449d95e91bfa4d5c3d0870d060e48aa49dc27522263fec1e5815928ae4a241f691108d17) (q (ReplayFast.packedGroup 6 0x4b1432080bb29ea0ba43b88366883f57a437c91a10622357c20f8d3e8d1f00a476594551bc113fe39e881708ae128a19ac20103d6089c5c1891284bf01049bf802904a2076c33e8ba304be537419a8e71016a00a441683cb90760fdc1f4902284bf09442fb8a5f2a92198433185fd258a0e6c9c6819d10a2185c0e9853d04be165219ac02904a22e8c33e894f05e31be418183111a2e107468e40418082513459b944d0172020430c806701a60f2a020c0410c3209441229347185a297c18d895304e7287417e404184e6010405c84d901aa074c1b3404180ca09cc02082c7a86e094a020c619185a0cd4a6681e714be010413bc2271702244a020c2f900821d543b1926c84e71864a6681e70bfa17dc33186610b2a09244f6833515fe226c73884ce843f034c1634029843e00a44ad41598bee19842d280110b2a512430b87e4820b12cc20940418d160be2014c029043e1cd4020866102764f4a020c02929ba1cd413980290cc2198c2d2821f0022010427f81590d1e0ff499a92ab2ba606cc06085c9267e57441788277020a147a347c6190d1e1ca4497468f86da198c2d2896d0aaa4ce227fc735005213fc12492aa89ff00a42fb86010e6a0db433086630b4a087c00880410c32165427f872b05461344266856903461a3a27fc36d0cc2198c2d295d3018a4d5c27f92248f3316943184735843e0ad4014860104e60944a18890711c91cae2c585a52a99097e12f889a84e700a4020821f04e51c861e4889a8e1b0224a9f44e984de579c2e480bc865b0cb4169858b1d6d0a8e307873484e73f2ca6e82a284bf17f42fb875d118609ca10fc02904be087c3868bc8843f13a412f802900821c841b680b9179a4d1c32185a5156e03543e6821f03a60d8a390c0290b4a537412f84e9024607e4a32944b04ee201a386cab72985116e22d853e8b57169431544e989d2097c3a18029008202e42d28ab717e60a849c3933f0e4225b449b45918bea04b41cf836289d301042748177125913a601485a504be2f24330866300821d0c1a3808f24fe02bc1c385f509d2246c31844e9808200a412f8bc90cc60e1c33084b98c2a1d92212c3690e550e1e2d295e50c1223c431843478b564ba2163c0d1058e1ab213ac2e5068d09ce133836484bf00a412f82751f960e1c2d286dd0dda537413982e18f2618b2159c5a52b8e501c39987290cfd09d601485a504be224401485a504be010458280d30c5e4ad4ab887330e5215a415982e12462176c218827485c30acc014804106921c5c65886030b8e1f3c1708c5a870f245401442e1856655c421e8424857f214c057844e84bf00a40208601070e13a493f825f03a605f40bb8165292a1d14267806501a206d446289790e520c1a12fc3870052180438b80410122133c2668a7b06cd02463319461040e526c2fe860104be525415f8935096e024212fd461040e526c12f8663012225e425c426786d206ec170826689ff0b9444d44e9805217f4987838689730c1c3c987c6870f00a43008717049227b403282511f96010452f84b91ce2075ca1a80b529ba1c3499188e504ee0e1a25cc0292a92180438b824913da09447e585fd0b2213fc27480290972010227fc38709fd16460148a5f0c021c5c12489ed04a23f2c2fe8591292e21441cd81cd128a13fa2c8c0292a923f2c02094dd04ee079c25cc3350c320c1c3d084ce84ef16443dd83c10cf900a60148277056a09dc0148bc9008212e401b827728ca4aeca4a827703ee12e47508029289a048ca73470da89625c4a6680b5036912e613b8029024607dca32944b0972201a151c08f28621c343cc80ae84ef09dc4ab82a28e1b00dcaad94310e1a4d024abc037128750c40514403901a4f4a174c05905631e1c4cb81ba854709dc01482e904ee00a4a1b84030cfa25fc25c83c700b248d43dd427784ee1c5c03282b100820a8c06980d10cca1d6c3c789238f0e133c1b388c58136111c46242a384ee1c5c1588a47054509cea6682729083248c0da42a380820d9c13b806705620a8c0e9938d0eaa1e3c52f80d5094f13440e984471d9a21bc9f3958502650a8e15882770e2e199213bc2b10f16019c0328029008250dc4c282ff062a1bac4c8827701a60344a268ea10c4e1cf42b4866501421dac4a382a309d20a063c586650502004a151c0412aaa06d4086808f00520d24103811f09820a8c4ab8943094e2db2151c0290546210458042818ed6026c46287690cba132213bc2b10052019c3c59437130a0bfc370899104ee07341cd80410e7a5254140493387d2418a140c02900820d241518c811082543a13bc02900820d24313873d0e52525493c87bb04e606ec4a384b90cfa0fd4151893284e70a04139827700990a0673982811bb92646158878b0f811d4e3c580650ea512e6a6384b8930b50dc158878b00ca00a402082530ba21ce4158802900ca1e2ca1b82530ba21b64020835f05c224024abc029130918ae3c9862a8ba3174437986bd044d109621282a319410ace1599566910f026c46243358c420cd2386c88707991646386827305024052204c59112ae1024892490793220c4448349998cf6029a4bac36b035606cc52f8771289a25d24c0c0151301265e14983bd0d7e205a3ddc7bb04e60a048094335866a09aa4bfc97f04e60a0480c4975868e0d8a421c38306bd) (ReplayFast.packedGroup 6 0xdcc2ab804101ee1e1c313834501ee1e1c04887c681ef024413e861906e6155c02080f70b4a1efa07bc09105de1ef4996827d0f861e3c3c585410c3201047668283271a0e6c0e9895f28ca4c6407b93470d1e0d0c1738505050d1ef6048827d0c320dcc2ab80410f7a1e1c313834501221ef43c387c784fa1f0e020935b28ca512a3dfc663068b19844949347142a04b41a247bd812200a413e86190c6216bc8c982ef00520fdc80e47bb86aa2de23a4c34b06a62daa367c6cf0e923ff21c3d05b04f645e2048c3870121004e3c58a29002616b437947a595b20c0c5f043eb87f20fac1fa904c8593413c13d9172844b0f341644091812208943c587a51c96111c00985af0cca1904020935b0052519457b8c4b079619f23d2c3870c4e0894394862512da1e2c02087bb03a61e941b586bd0bb6500c9968a5f01aa0bf4ad587bf016a038c20547bb8c4e0894394862512da1e2c02087a50d7a176ca01835d14be0bf4165887c8f4b089439c809100821e2c51494a28a1f145c2878b4884470104111937917021992351c60f0d451d4e8ba827b20a91b0e36185d48e931b3c9264735aaca47a41fb90388e5746148c483ef2319183681590fb04f64582112c387044a297c321804128061d8ca328af70c191be681291a507f646ea112c0910cca1e1c7668a5f265a28a402094650d1e1d249bc822506cd1a3e02087c3265e4d1ca254621a00e3fda096c8af0259177e87b9133045a462a048c091070f034c75080412aee00dc04794651012029c1e68177015d0246aa483870cc216940488764884b16943d24387870e169402087a4870f177c2128177011e010433194dd015e0e1a212c5df0c421984abb85a52936081c212835c8c4301044e1944d06b626549a394612ba118363a487c28bd300a480f90f104f6455a2efd5490cc601041c3458f807e163a2b0d4bb0de5006e00d84ce8ab715e42c286a28a3f079c2fd85f50dba1d94133841f8c4209aa1d5c62103750d16af2895e852b16cc93c428586d604743fe92a6808350dc02042818436097a13cc355069634aa13bc27721ea0fa48784277805209e48ad83e922ad010602085570052019403382770c021e2c14280d301a233d405080fb0a823a84a268f650c7e184c41b834505e22df48e188d10c4e22241404285808209f41428245268e073417794c700520f2a142c04104ee1804032855704a603ecafa8a5f0be228fc28f85ad0cee004a13bc06700ca01042ab8029050a034414a85411d4209dc1229347289a53841a2831b06d61dc49b682f107da2df41e3915704f243c2174c0d101a64b141cd94e9118a4db2141c4ff06aa26dc6b04277850a0a54750854101a2034c03380650082155c0148253040207ac134834504ee1dc49b6839b2bd246845be82f084ef4dfc10081eb0a8209da134c28304d10a5614280d100ce01940208557005209249a3944d1d420a541b5877105d24db417883ed06a62522178d19923260fa48cb42958cc2198c1428249268e513412885f70bfa034406980670082155c11483ab07da107c29e82f1292a2d8449a81b5094e12dc14a86308a7b00a476582791ce90bc617482f0883f00a4876827922a50fb601490f704f245721d5cea10052466477690ef225e464c5c387d10f2a0ba4a4b8f65232a465c1e083aa85d32484962428580ce0194020855700525524996827d0c320a14174854105de107c1229347039a4fe457f839b06861dc4165808b07da236c27fc029298e3b349f391a087db40741f69196883f0104177827d05d20a1430c8029050e094c10981cd15fe0e6c738841e85df00a447742e984924d1c48b428586360ba213ec02905de13fc142827d21b513fe014856085d3010417444a78c4a29ec3d084cc86e7533434742ef8052514a174ccc3050f00a48c1901b050a43b212fc6250c4e07ec4c640918e5218543184041a86e010412f80a11eca024212fc25f0d1e010430080650142150407d867d0ea60ba417f83150c2600a4a6391a105de0d9c0e9828701a90bbe1a4873d292a1be459383730f7a2074651810f110a13046868d130ab6343a174c6130c7e4dfc3008e0304a617c445b8a3f02822624643425f80821e2c300802914be4d6c07d860d039a074c1b3873d298e0542048cea1005209cc0a8404184be52cc033825f2aaa010404882e901a2034c0328273292a0bbc332875b12450bbe139949501a2034c3b58d2103690ba606880d300ce01947018253040207ac2a0937f2aaa06d417487871d9a089c177897485d308040f5854126fe0cd43b882ef2abd024612f8091292a09ce0be87ca81230944020937f03b6253c033825f2aaa198433182510bfa03440698029012218c430a86170736210477582f11e010246330825f1d4209442fb873904e6133c268809102ee13fa139c029293614f4ace899f2315097ea1b80410052097c33e82730f1e39c4a4a86651d3a184c143ca59079509ce12f82730c824e3433281d30bd109ce174824504be297c18d84a703d20a1c13944a785d2010412f831b14be1a3c0338065099e134436385df01160d9c253877081171e1c313808a85d3097c2a0932d00821a3c033937f1c06094c174878f1ce252540eb828d10de1cf442142e984be094c020937f0d1e150470182e900522e8c33e841fa98e107a174c06700ca)))) (q (q (ReplayFast.packedGroup 6 0x46820c6d5e90ba60632153ceeb045639ea0c6c2e9271902ce46b88d30bbd02460c68787016602441b58229054e2cdc12d8a7b064e500c4a384cd0e96243a193d4950f0e19949369543094e1dd2153c0b3012208a41938037054e1d8c321940306f10a9e1938037031a1e1c059809106d608a4020866524da53747e58b130c4a4b1496f94652aba550c7ad8e1f118e029c3458d1b0eea05441b982a707a2452c1159126854f0a9c6014373854e2ffa193c041016608a4048818d2a8651943c3836b14be4c94193866524da53747e595e5267e1a2c70f83e30eea1b3c0a8822b2282402c1fd914c831b02cc0c68643045202443b1940306e600dc1bcc32115b50dce0c68229012202cc52f832786420c9a1a3c5a512b90c7e8cc916d240244fc8899209259242820c6c229031a02cc212418d9d9a010405982292b7606349bc8f5b017200dc06a81d309ad063611480b306421efa059c18d0cc2024435e836b063e0e9c0c685f50bf602cc48d431f831a07fc048420396fa09a20ffc5fb0d7a1e2c1b5894a83f33b349bc418d8f1601043328641025b059c60840b380822532048c22901660c7c04887870082157c09685d7031a0a9caf6933f268e30245fc80ad15b90636048822901660c7c09687870082157c8c595e5264a387ca4a825b0b520f7c5cb9184825b1e1c11484d910621efa059c0910082157c114812d268e02cc2fd81f90de2235c37481ff292a075c29a8a7b0f8645dc1149347008244b48c8818d2a520dcc240908483ff08a409680b30bf607e4020855f0de2235c9a381ff054e30142188bfc83ff08a409680b30082157c04886f10dba17ec2fa8eeb074e550c330891a817b387c8c540b384520c5c3df40918452024418f80bd008202cc59b878f10621efc2eb81ff054e2bf46048b4d17f2070c9dd41ff845202cc0eb80410abe02f4048831f166e1e3c41887c30f7e462c10184ff03fd080ea6e9497230a0f048c340b38452024405e804101660de43a18203268e0e041148347268d080e153822904050de60598041012208a418f855f23160de47a6434792624cba101cafd18122e7c5a640b3812202f4020877d040502463c580bd0082157c114812d268e02cc0eb84c509861f0c04881670bf617d437881f9076e235c47383c1031a0a9c57e8b4d15ba2d5c600418d872646120b3c0410cca044c3e540b3845204b49a380bd0082157c0b38229025a02cc3df80410abe1b742fd81f911ae02f4aa1818d2a6e1df20c6ceeb0bf61e2c02091832a121642096c78b03ca20c49bf8643156e4d6c936812d09d102ce37880b282cf0a9c5988afc81674d1c3c580410abe199408986410165046e752839a817b01042af822903a61ddc1a48557031a0c7c05e9495166e1e3c460883124221f0ca6387bf2bca0f7c2b8856d013602741a3816702f202bc08d80d103691efe11487cc817b08a40e987c3031a0104347855f1c3e02f43df47cd83ee212a0c6c7770692155c0e980410abe08a43c587cd292a2cdc49388c109f2130c41887c3298e1ffc2fd85f50de21b740fc83b711ce2b7c46b81c9031a044c1538afd04ce51da0c6d185078206323ffc78b0cca044c3fec837182102f615387fd1d9a02f23fecc0517f2556456e40bd83a64dfc05c9347017a55f42848f6a8f7f157c3df8291039230ac637810f223d1f363c581d30082157c11487c30f9a17ec0fc86f10702387c46b47cd808219949ad8113016702cc3e5d4c7106d1f1eaae840a8f874e343ff92c48dbf1e2c08995ed0cca1b7c4a5477783a601042af8229062e1ddc3e19495166e1e3c49388c1261220c43e5817d271a035405a93ad0f8d1f2e1149183226e473457e95e12a511f0e3bb87c304051dde11480410abe0c5c3c58777292a2cdc46087cb14fa460a3e5d4c703a605f49c680d5016a1f1e1f085708eef01042af87768f8701043e1855f861a0c04570420380822bbc6368c2b0abe0804101934718091dde3bb80410f87543c1bc94fc8eef2bbc6158c6f021e1ddc9ea47bd95ca1ef4218937a8b1b183c75540b398862ff46118c3b259e080c059435786ae2d3a224cc470b1a30f21bcc4310a2a31220c6cc3f189230ec61e8c410eee112437d83d1031a0de23dfcaef1e9a1ef628a8af48efb4cec637468f8efa1ddc639453d95c62b1228dcaf506ae2b1227fcc4906ae2d4a1a2cc47068a1ac461f44d7912e0d62059d2e1016512e626b8366874b1b1c26341ff984607fc5724373807255740814345988e3cb45a94287988e4e04611428383d60e9213bc291183509a6a878c4284470a4c28d409198922b945a98b571879010602081f7012103de90e921720a5024611180f704d23a84048853d07da0a0c14392c504ed0bc648d933885070fb475087870cca190413bcf6504ed024607b8ea104d24dfc01b82230f0e0244020802923320bc48c986650a8253841e39403050509de01482768447010411182f104d214f433085a51d9a18c425c933885e303dc93f809100523bb414392c51eca0bc2143c92101ed09e63c5935a844709a4111853d01ee3a842a08037012200a4766942504f213fc8d0805905d1088e07b82691d42024401494e126fe150401b80412332464c1e3828300ae088a141c02922aa54945e18257284a2f92134c0f701a60244a268269268d03de048827d0c32) (q (ReplayFast.packedGroup 6 0x41a491c83f124390286044827080f3451c03c93430fbd024607b92171265010602080cb017a0434065809101f602b405080410bee198414081272ade155c482897312c60d2415e410d812203ec2fb80cb015a028433094c7021a52540eb8a7b0a6a1cf412f9497099a155c08d83691e663cfc27a8f3b07822df2086c0ad0122198406580fb0bee175c0508041022204340958e1f1e7e0492095c0910cc2032c07d85f7015a097c26781a7023504362ab895112e60d2415240918196010404880bda7b60d62048c0a10122380c08680ad0f0e01043328a290116044c32081192316019c9fa80bd059a525453d85350d0e2a748424091815a010405080910f0e199408986411b66462a086c0ad021a03ea092c4cf0237189c3c3881703f6226a086c78701421364332863f2a0e0b1a065c0ad014202440208ba9018f18043c380c70cc902f633281130c8202f2063c63f0be2073c45b40ad815a4d1c0488041018e032c65782132565032e06380ad268e02e459b937f0142024402080cb0bae046c1098acd177a2eec5db8ab10a2a074c0cf866d175a1ac4086411b815a032c1c093468197031c056934701722cdc9bf80a1012201040658213159a2ef45dd8baf176e2ac4218855d0256074c440834f0f8621a45d68bb116f604361428bb4819702b49a380a10082531c06595e918723042065c0c7015a2cdc26784d10a824dfc020839b0ff249d408689cf025a0c72063c0ad068e09e4056c12503fe0284020811b292a1e3c0fc80ad292e082c90884cd0a4a031c0b380cb03920c446048c5118c22d7c6838c6681971a3c5798af515ba2b9c5758ac515da032c31d86b10df60f443a893a482cf086418893f4818f046c05081250f1e07e4a4b8091008219440638167231647743cc8619031a45920b3c0a1024a046c056878f03f2525c0b3820b86d61e3cab786c7254e12fc15d81e50b924de48d886810bfa0f2440981ba82cf010408d878f03f24fd40e481ff0d1e086409285d72422059c94d841d1899059e27f8344815b046c3c781f9024a07fc0508091008219440638caf292e02b48ee918b0f323b3430c916502ce541c89d40ad808207fc08d878f03f2086409280a1292a16a4657820b0dfe175c0e48287097e0884056841d184908863478bfd189230ec6118221089218ec35988c1116a555c62042878082028408d9495024a16a43c781f903fe32bc105868f0432175c0e480ad253630a2110c4ff050d0866623841d18a1082e572884911e6474c25f838d15d107e632094fe8237046c0ff81250142133c0ed956e823701040ff80a1195e04940488651018e198c3cc85a50236186470f91651e7e462c3c984cf096647740c6c16703b644ea0b3c28b041504466578aef04320442092d4c703f207fc5148357040207ac050804104820634a4a81d70f1e0ba43c987c102ce247c5728c470d1e0c448c2919121da46dc092418d83fe0634110832786220d62110c1ff00824f6c579421995ca10c4577418d83f20d5c1208067298e088410c81ff040207ac050809100820c9c88391d309a211b45508c39031a074c212432783f20d5c0338221043208040f581e50082387c05d8771084907e60fc835684430d5c110806511f10886766822083ff0c9c1b9860103fe4c7a1b9c32703ca02847258012864f0d5c300804101222b345d380a1064e1e2c33081ff17560c0c79f918b2276147cacf435781420b1c07d43278f1602841938a290cca1bcc31e8900864f02440208601064e07fc5d543278c0201040488baf159a07241818431176e075c26187c3176a54f432a42818f0e08040f581e50501062e0c581ba8143028412280fa863f346c632425f87364e34ace936e824f0dac3c3825e81430284128812684070d5c61041278c660282088cae1277e2bca086cae5188e308c27f82a481f702440208ba881434d1c17f8041021a06f40d081a3034e075c0e98a2901420dd417e81e901f61e1c31386250116199452482cb0c82387ca638837040503ee17f80410849028617f804101421e1c3138665062e044c32080671c3e49e441b837881430bfc04880411d9a044405080fb063a049c70f839b039a0d9c431431d95de146c3de40fb86e603ec096c12708620c9a07dcaef0a7a1ef2050d4c705fe010436f80a101f620dc70f837882230bfc558410d863a0dac0208a2906ea04343c383a70c4e1994524863f0c820c840328067077649e48d08c10821b0c741ba82ff0082129c125806500ce0ba4086878f0259043676683bb1c9650e451485410082387c56f8c1b0d1e111c9a38041278a4f94078810d02220bf426b81ad016a0344437944b105a0e0c077835f05760c7ca048b73186d135e1b580d50ee22662174c2e92719129e1908375812201043c583150cca19040b38bae824f049c0878c2b16a230ba093c1270f72206434795b10efa0dd2212d53718350de65728c2309b6310a18ec31d06350dce5a98c490bb2310a174c06700ca0e6c320936d0cca56743ad8ecd05d10c9e6368c2b0efa0a9218ec31d0496010405080fb02260c9c75087fc864f1b2c06a8041022618f40488651298e296441b86cf18be20ec2b593fd0ef50c7618e878b008202441938665175e1f0c7508113106d0c9e2a0804101225524996938d079a0c743c58665175e01bc47d8113007a) (ReplayFast.packedGroup 6 0x10ac4e641ab83964d641ec41a38e5a1c8c253417587f62e6209dc1ab034504b60ba8169036900ae015935f0056202402c8071006e04ec3b5882506d60db40208321192e0bf409684e907963cfa190c02b10120164038803702761dac412836b00823c0417e812d1dd62b545ec8427074d0bf6a8f813a85cf10c467f413b80e2010401580d310120f3402c803728ca04ec5b080a70c8a3a840a842a98aae05dc3ea425580822494603423d82e205940da41678be24e1a073c0e702cd08c6170862e845b27e4876420b8c7e175203cc0790fbe11fc105422b8e1215520fbd1e504aa146c1f7903483e316749ff81f082230e6c1ef40f785223362059c39b07c900aea6381f7005501be3c286f2805701bc1a7802b00e208f4596406f869e01bc091802b00e22cb4a2b80f702b901be11680b300764bb4115806f00b24682059c231022208b417f807114be0d3c0594231822243dc1168071204a00ac8de823b17da185c8dd8a591ce203540e9935117ae2d1c845814f240508b60fb811123160be4038802b0c2e296406a81d31ce204448128bed2376462c18b82db06421b2c8d286eb26a246fc84584810816121426091b90b5220146d482e723010446a63834f00564b540158071022250d473880b5105904461168111024601c452f8231069e0aa4a2b87cf178e1a7c21b8aa8855308b41a7843e845b0444118834f03ee293452b865304722f62088c071046200ac1a7811108d607dc30b82a914b208ec7388be9086208b2154cff707ee43c211ec5a517e650ac3e74231805608c4594803d29620e54a72848700de01c4a32857b00a62cac29083e4846300ac1a78321062e1b84377836b073601c4595823d0462048ca2b8c9708622f1a118c07100560c5c1b583210dc21bbc1cd8b2b14be4cb4aa194652aba0bf41f2823d05f20d3c0fb82310f9e515c8d0940306ea2fa2118c3210dd608c418b836b0dde0bfca77896105520e321bac62107ee0dd21cdc61b0c4508c6118908e81ef048c3e79457192e500c07b423d9ce208f452c438d869e0e6c1c642fd86d60bf2205cf4d19e108f630d861f12c108c6270908c83fb138423240b7a09e0fcc909402b869e15dc091802b1f9601c417c94dd2a924cb452f8ccb016e15c40fe80b38b4a181c2e488e901662f3a0feca5f2a9208ac30586e90dda16945f986070eca17244748aa90aba109c26184c526ce0e9c3bc82311c5500ae2bb802b05fe0c9c11e81fd007a01bc7ad8055148603845e7423d805608ac2bb8123005207dc2048237175107fe11e8237225100aea63802a8277044c09d8c06805715c41a78577024601c4aae9549265a297c05b85df06420c5c37581ff0986131473880b90816325c62e90b708f21204015921a83ff0c84375834f0aee048c0389549265a297c05b85df088e16a426081ff055e2f440568c5d216e143c23f8cf083ff13e45eb8bd917a62b443bf915103fe2d1a223c34f0aee048c0fb80710bbe1b3c11c8446816f557405b80708bbf332c4458e7101720e0464b441d878242e21c0c433083a33a20ffd5490702074c0ff80d5069202e4a7e8bc68bb3044c3ba45a997aa2f5c4b28ad08b2316743f54447a43e111c91d455d91da15722bbd4c704bd02de99380b70fdd0e6e6788cf3109e2f4a115c22b17a10bf67b1839b05f900ae0159328871b55741c68cd28ad738e4a7486490afd157e3558eee8a0b469487b91bf236e422a193c505064e2b421cfc39f12d2155a1cdc03907363e722aecaa9074e10ac3d2453d81ca1fba29ac69b073d073e0e791068a4b0dac35e879282831b9c0a04521a65a50a420c4425884a073228fd02523660fcc8dd451ba3ca40c2274c433083a2fba26dc7851279135e3c2873e894f0dac4c64473a40a41a40a790bc87970f2c5ec446ba35640a41fb91bc88932aac0cb444787e241aa19dc3fd26320cea21fc847061a15da212d4572511102e6558bc4868f16ec1a342c380b20b0a050c13701410fe6845847f237d0e36847838d2119065e3fc81972a010fae3af868311190f468cf90870902464a1e5c2ab17820c0c56743a795ae0c0c5ef439b83a6102a1c6d4eb052612b42354381880a14821bac37523550de643282a085c316b439682e0859b46948c091bf059a422a1bad131045e43c21b9c2cd21d502662bc809886af162c44c434f808201c21a3c23929f5050636d87930281068e0d1817e868b1014470407784f601da18ec0291d810be6128863285d31d247ba42cd80661fa2015c6810055055e0148156857b527446542a7890244d209fc405102104b609f812c84b71e2412d42a59d8a1ed2102c02904090a1e3138625008200442ca428384020a0a140c0150e3109e628b874c84e341cc841827b1fd9044e014811284bf0f2c41d91b307e2409211fc2cf0685063e21f818e846308c483e422d96220c345eb422b861a2c32110cdd5196a1d1a10cc2f928c61f22048c3eb0121082e239823f244d07fe0e9932d281251943e341f9a20e2a848e941cf847247aa07dc73501f60fe48184019974200620cfcb11060632fa0c6c3031a3d059e07581b4827f07ac11682311ce904b615381ea815b0244056412b803a04fc7de41258f161bca088d18507ee406a086d18f078e461207dc73523ad03de2048da9047208ac52e83c12291032e1e48682815b))) (q (ReplayFast.packedGroup 6 0x1043bf862f00820c2c12d931d02ae0ba41e8406983ae023c05781b5008212e41b387890616096c07391b105e601a4089908d02ad1f1ea1d802a8f870104ac1862e8f8300ac02081e70f8200743e185a52b063d123e1c02b03ce1f040eb9301003a512a3e0c06710de1ab40408e708c8b169448e44b58c8a01aa115c59504563ada030c4b500c1016ea7a805b044d063e5fc818f14d91efe02c93d287630ec408d41f383e6006232ed50f18d514062a1850083a302e44f6865d06f107260e881c916211ef608989ed0efd1eee02089148f7300a4acc8c6a865b0aac36740e780820cb4a2e80e6886733645b68ab319ad0b9e21982e680c3018408f44bd805212f23dac00b29890226487811d011206d234cc69906b112f60208c23188e310c572880b1889072e5ae84bd039631fa25ec4bd06a60d2c5bf46c98a2e1b223d9c04111151d2673b87488f4b00a402095c08f0316f4108477f805223d23bec293077918863108cf28e93466c8c983ef232d193e101907905d10e7e327839e867f12e419f44d78b6218b225ecb55069a30ca19cc57911bd07ee2ab81fb09ad0226044833910460b5a1dcc51b0979039e07383b88b1353a42b5858905b11406a2584b8863b336466b8c1116da140418e42038e92080a1dcc3b916b20b42222cc111826305c606844517ed10f660e8c1b087a3042387cebb19fd1b263648c6489df523c98c826f0e1e13ba3bdcc8119fe1dec5ba46d38bc21b4a281c62f0132140a3bdc63918611de670f87348eef457c87c477180522c6a12ed1bd04ba46ba3a9c6b304f91d466788b0f12ca33b23a6c1131176544a3a5c21326051d261a987ba8e87044ca89836d03750b4616888ce8e6b304c5fb8c19108a303a38cc0292a4d1bee014900e89ff029401f84fe86e70dcc87890891f9a45fa1b9c9f906e643ea2ecd08d0bb201e2362cf4d18351a8e7a68a8887ab33841ea8a868a771474793437d8b5a392c35242c98592446a064c6c501910dee2d686a286e727e41b9907283ff0dec1be920c803f007c29d41cf8df607fc0e746fba37a43dc11d918a8de7108c21c8ce689fb234445780c8892f0a0c113445b892e536a00fc01f09fa33f2188c31106b1032e29f845b0195157e39b855e8c93167472885ee8a43148484d4271805209c231dd24f0c7518763c4942086f310141bc43b18c920ec214cc61d05311bbe0f488fe8dcf079c4c146df802201044d846cf802201044b742f197e60bc215fc023057d17b63aa89968767026c1d9451986d61dc20acc04102b113de2d785ec838f11040e3447386d213da172c2e528b506161508987035a41ea09acc21169e146460d40ff8b9e04d40c240fd81fe03f40134025804a11ca364c50b16b51b0e08989872a251ace30c91f327f11ac64fc8ff68d57044c14e95128d4329d415c8c6a871b1cc4393838d0ee9141628283ed87da466234fd1e323a60fc481b45278856260434b40eb85aa0b4c075931c87131e2429383888d3700a4a27415796e230546798cef0f02055a14cc29915fd10ae42f842b0d2d10de34d8437087229da34dca75087631aa0c8c27d181e305c60a8c190322303234ccadf1056306a26ec4dd23311a4e24881828a371d5428d468f8eea042a188c311158d0c160d283048d1b1f9420a864907790fe670e91b882ab0fe48dd402582aa0092308c611232d12ae255831a8d0b122ca6c466d82da05841e6441d878e107232ac00f2b191916abc84cc885310cc214433185d60cc40dd463d8bbe1062168c36905a118ee008952305b118ce12f85fd0a4e1a5a311c78926cd18861558c7c8c3753d409fc3fd027e57a42bc958a8c1712fc9da415582a605547f945598e461cb433f429b8d0a0a6a066c0cd0ab1181e0f38217052e246a302c163252904fe1fe95e9027e424414d45fd8bfa4dc48dd45fd97da407c1fa902482ff0d140d681a502fd17ee10081ea8beb1a5c12f45f3a58649a425145df817e17ca2ead4a9069d016e02d84188abb106405f869683331d5c0cc4291852233fc2ae8c8082b71d540ad43b187621b0a0b1c16f02c606d22e7c00d1d7d16a62e287748aef501ca6f84e88adf1554302450383f61cfa0c8c5030321157631c865a8a77007c68145219fde0fc484f451b8eba1d8c3b3818a8a1f1a5c29d809086870d0c54544ff82d6243227bc625121113a61e484f6833730f454a8d4d033634d2182c1ad036e088a049ca7501262d6a03ac359060a32ea004c009036a01d405f8026894302143d9438d89660e3223fd31d16fa40ba235c8db09fd119649d88bc88c710d4812425984b20ef400a80c30d2e1f920e0c10f038111263f2834101860ef2223cc7706b110fe0468448885b28f453c8a7528e629b21d5d4c907563ada043c08707c910ae04381b4884f0d641888b1088171a64350859487b319e4231430186022f3a1eac42d19e10f2e5f183d526310f060bc80a485f757a417d43b981ce0b521dbc60f09410e9e2aa859485f755bc1db83b90b9e0bea1cdc041014908b61169184871b06ec14986c886eb1a2c17b434f8d2615bc346430d8052462a180c30d06022c2a16bc0e705ad03ee07d873523a50d0e21d897a86832234209432186820d0c132887a85fb41ac1e1905882eb412c13d9170816f0f141e08752815b12549b34091812202b40ba80b68397) (q (ReplayFast.packedGroup 6 0x13421dcc0b30c0213441338041002217dc2d2859502420ef43d0845707760ee2151c74505450ef60598601099d099e02080110bee16942ca80b30c020ef4133850108ae133a280c0b30c02133c02080110bee16942ca86610cc61e841dc81b107770eec31884618cc225a41f2850684cf0ef402080110bee169405986010cc2198c26387a104ce0d721dec5f70b4a198c0d08631037b0104008840b08c10686059860109a102ce30085f70b4a19843318041002215a40d380b3099a046c75285e5008202940599315012102ce2f28041002218043318569034e0ef43ae80b30342080c35781bd0bee16942eb824f1c960294373827d017a32cc1ac41a183ae1872059c6630ad2069c0d085e50bee169433083670c4a0a1c2a785430166140400692790545150e3318569034a4fc21e4cea10b220a8a1dec6630ad2069c2fb85a50cc2010400887930b2a0ef4a6e82a2877b169402080110bee198c2b481a70cc206ec4618267097e179493e83610a2220342a183bd2bde22ac40741b1879206c496b41f38bee169402080110b2a0a1c0f946138082409c0158fc30c260c1c2d28041002217dc22e4613a37647a430985a50082004430f868b0c3218de3a087188c3f1b7466146138b8a1b7499c45fb8936527c03993cd198d03de17f80f68bbb1e2c2e845d5892a1a1a0c4c7550eba1d8c0c445c1892a548ca6944b59d4e228c25a85ab0eb61d8439f862e8b5701042c8c4e527a512d6022802b0b22008c2c886e90936535c2d38767007e040c25a84d1279a538a2c8d4d70b21040e01f81030caa008c2c745918b8207aa2c7c0d301a2163c18fc5fb04b90ad69e6831e82bb0ad4020815c8ab30c5401541d78b5a075c2ac415f8caa4d04268925100aa014c0ea815e8aef1694a0385770c050d563c7935a86970d54610834b199d0d5638a8355282515fe19e9456882b104c14c84148aef1bb436e85aa8ad7185c2c3455d8fce055a29ac88326390b463aa82eb05a1143e33485dc89d31cdc249891f1c963b343098f4b0b5a1174195419b952a34d4211819a80b737f4a2b805a84b30964258c55d1c91118622e873f0c61117630a893e888b198c2d2804100220c1c2aa88c90c110fae58f82f687bb00a42c88fa087b74a24046930328950f4e124802a874f1af403743a38052194c62243a1848a00aa1cfc56b00d50dce12a82b485e7062c3be41c1981a30446108c1b14d6070456f418983760caca1e818885cb016404f42bf8936041a156d3cd09a101c60118070844712cc111428fa11e0dca13cc9c30e1a0602098ccf30262332213bc655020d0976129802a847b08a4015410984fa04245a740e786b22b7c60e8c1117ee039c5354225913a00aa0f4c0951509075e3c385a70e4618943308903074d0746961948f27ad072632692810ff20a7a0c1c537102a060c1ad92a0838f08040f581e50a6906ae0e7825c8287010431080f30f49045e15c86d30e9d043e33580d9113d039e0558639055a071a070c61710fd02ce13684b880c3010421e806080ff03ecab5877480d3518c17b86770b29008e01580670f7617fc93c802280c3039c13b402d83a21322011c7bb0dd201fc3dd802b04a209240308a5f01c2008c0348041111600b4a5b8cb719a633645868cdb23da474c087848108f606aa016c02300d2010444587bb00560944124806114be0384a4b824f045202cc67f8ce7033e47b48c591dd2276441c81b802905560e8c1d0802d07a502ce3dd802300c2297c0348041111600ac0e48251049203842eb8117155202ca08bd5b30c6a18e431b89ed18f502ce01180690082222c01582510492039c8c5407f80c2008c0348041111600ac12782510f7617fc1248a5f01c201fc33e945d0982111203fc041117d01863dd86e900c2008c01580690492093c2eb8041111601fc05987c681cf01043de40b386920104a9c877f24061dea03fc04100fe020ca9c80810a86222c3bf915d237e0fb487b9133211646cc4598c1d169e306c147827880ff155c01582070d590186068802300561eec2ff85f900d2092412782290082026c445807f0c5e1c54365806107b605f41ad93e10efe423c8df90f72116175447140618f0a155c0fd907f09f21474373895505ca1dfc1f6873480471eec37480b3011e1eec0158065049e008c030876b0a0e02bc3e782d9055213040ce40618056094412487bb0bf202cc01180e7168a034c05d806900ca019caa580270aae1b7408b949b2aaa08f411280610962001c82f8628822f155c0be85570692103c4d686df028624aa073c0d3011e07a4054954b0d59008e015824f0176019405980d3003a023c15f87bb00ce17fc01180e70afe010496a40e78ec61da41f540b3817600ac3dd85ff0bf201a40328041265a5524073801d0046075c44681170982117434687570ec602cc4bb8576822f008c446801d017603540e9932d0992045c23094ef09d2143a0ebc02b0f7655240738023003a15fc0eb858b0eca1c2c1f241d7aa9215fc2f1861f0ec9039e05d80d5037a00ac2eb80e70d5a0f7402094c281cf1b7c2ab8349081e18e432b4069805609243e08069286a1eec2fc85ff0f1a1b74aa4945d00821e4c1cf85aa80d31f0c04d892d00d201fe37487ba80d31f0c03f80d10056093c43394dd01361f04124945d01ce0d9c034862281cf) (ReplayFast.packedGroup 6 0x1122112c5a505e1079e3b385ec839716cc1db41c983ce24da0d1c5ad0345068621d84231a7904ee384853706b621d2065c0cb00823aba065cc7915090226250826c80b70104a24402d8c5e032c01680b91ce20204ac1402d8c5e008c01680cb0172091c30c81e702260a841d0805b0b5e15ac75084db01424a0452f8351239d016e0168029019600ac05c824702260a8410983a10112019c09d805b084a28c421e8adf2b421a7a09dc02b0172044c15083a10426085c100806500ce008c014836d03ce1dd44b4806f09a232bc25e8c3906a253ac94093570946023438486ef0641016e259833c805b022401680810f8d00b60658089139e00b413293570f66072c1ae9198805b032c015932d0c5e02e41b682470c3200b42bc85af02761934a2b874b2606016c0e494eb09661a3a09dc3e304bd00b601581e70d5a3dac032806714be4cb405c836d0c32028409d835108b2181c12c82cf218e00b209dc70906da19340d08969047e0d1207fd19b203a0fec8c940cb917e16bc06581cd289a0242065c1cd289a3a743bf825e8143146c06540898c32074c3178089289a028413693f92b560d6c98d84950b9d022631794cd279a03fc09d87270a6e02243ba897d0749022605c93cd03a60a5c04484c8827703fc05c862f299a4f340e982470c320894394870d036a0474267897d004600ac18a85f081ff18bca6681d3048e186407f813b044a1ca4399835b062e0c0498c8f6b04f200542e7849912d609543954225817218bc0e982470c32079ca35819913860ecc150413b844a50dc09d422583a6079c4e183b306b606644f6413b817253340e9861903ce51ac112802300ce01940da82af0a721dbc25b84c112d20c6c14b825c81ff02e431794cd279a074c0f3873d0a6e00ac0338065113a13240da88870fba03fc09d425981720de2123c5ad117d088e30c81e70b4a001c33094cd05e211142e48709130e107a0f9c5850af234b20ded09b078e42920d8c7890eea15a20d0d3030ba6515a0cbc62f0a3a10042ba80a4830b00d42ce802904723e4c9fe90a6830709040154173881a21c43484169806e55ea0acc6410aa104b6052901c824f17a43bb83c311b902ce2d28c630c0616a4a03401fa6820294029805510e1002e00586272961002e059852b0016007c320811317d6097a090c0070cc9042602080110761032e45784ce8167002c00f81130bf9007e0038a46803319943208836801b061c084400b801616ac02080a50a6e52cc75087448017010405285370c4e18943c380070022002c31f86410226102c0de817702ca05c49e681451d42512441b81830599002e02080a500221e1c29b83c90116001e005800d000e023c74e824f00820f0405786010b4a19843318935014a05cc2998979006e2432006c007011e002c74e824f00820f0405786010b4a198433184d1099a1594a16867b096e24d2004c6550fed001e0058007092a010413b4007801617dc2d286610cc601040048007001a162c00c8eb907961c641fe95de8033198c00c8661001a001c005824f0a9e002402080110b4a17dc74e80b30c02007c0938719195e06141238570803f392c006c0410b4a17dc37380090cc2509c38c4007808200442d285f70016324439e80070b2a1174006801f11fa0d7a00fc6630c02002c12785a51922198400c8007008200442fb859508ba185c74e8935001202cc00f85710c6e32ba00fc2eb12cd0036197816910660d92003c6010016169402080111d3a162c0038eb9001a1a2c2db400d8032001c005873d02d20cdc183400780161cf433080190cc6153c30085a51922010400885f71d3a001c00686bf003e55b48138e230b2d007e33c82bb204e165a006c5f70082004413a860106c213341c284ce800f1694648854f000d002600c800b1d3a18042fb85a50cc2198c020801104be185c75c85950a9e007c64880078e7a09d4003825906c214a49f640078a9e183c33c86bf113609fc3f988f7000e003400e80bf2ada002409685650195007e33180190cc2010400885f70b4a002c74e825f0c2e1654127854f1d7202cc48881210ff21c8400f4121982229ac607843509b902ce014845d04be185c2ca86310316153c39e827d003f10fc0cb92890426016a00cc00b1d3a1804020902706d6330cab5400b80160104a18400b816617dc2d286610cc60104008800b08ba068400c858b1c9606f400f83e50242512423087e50dee146c18241218b160f9402080a50c260484014851e82431b245a7401f8cc616942fb80190b16068405986010cc2010400881b080330684020800b014a093c00885a50bee117405985950dce0a1c30b801f0c2619f400c81f3169e4e7424583630049007e0ac81b70241002e059860109a2010400885a50bee002c2ca8617077202cc02080110b4a17dc22e800b049e007c3a28307050e18049ae84ae82430c1c02080110bee16942ca86170cc60564a2481ad034a088c37b401f808200442d285f708ba165430b93ab050e02cc750801f02b206b40d28180803f02cc00f86128017093c02085a50cc2198c2c5812107ca0ee41518ea124f2448c0058266877349f42c88090836306c428d84ce84cf01042fb85a501661804330866304ce093c0528ea1011e0104008859509a20f2407e80ae84cf02cc30080410022099c1dc818701fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c39381852985076e0fe86d083531b9438983fb0e390616003837a818b0f0c1078081a56e0ea203dc0c50102151c0c2862f00f63d94a79871f07fa096c3dc407b9d421b5438e86b500f611ec23a84810e261b449aa800280f7020437e807b107a2174449883f0fb61ad4062862f0e2a112c36883ef0e2609cc9aa84df000600cc1a788ad0d961bd4059935f04961c6c36686fe830b0314040871f0c5e06147b283fd2a25061601480a50a92151c15a416987860ea2062c0810dfa1c7c0148ea10e3a05a43c78113018a048433286d526be01ec37a883f0fda1f6c0ef82050512076c38841698e3e020401480410a9a151c62783fd1611031602094f325620292040c71f005200b42a380810d424fa40c24081a89a00a401680810a9a151c1118c4f018a05a40d4422382261864a26878f06aa49b41118630877318bc118806e85af142416b419f955237640cf419ba11a066a1dbc6cd2a2e1e9a1b2c36501210ece38b8120876325f4268430382260ec20c6c18d240600a4613830315d10ec60169386831b063459c411183761c1c08841d78e72155c0eb400d801a0e96089829f2a2508be10b822e87472b0c5278cfb15690a1e5438cf3085e3382026c04d050d0626026818882b301340ac415f809a057a1c8c04d0aed06c602681b083af01340eb4109809a0422059c04d01650e36026866c870b013425042f3809a0bca1bfc04d09d10dee026844486f30134322422b809a08aa1b9c04d0ef90db602685d886630134198436b809a0dea1b4c04d131d0d96026842a86c701342934361809a0e321a8c04d0add0d36026860482c701340b1433d809a0f6219bc04d0b19072e02681ca85af013416b4111809a0442118c04d0461046e026811a865f01344b44141809a05020c5c04d03150cae02689988567013415942b1809a0ac2192c04d11f50a36026828c86430134481405f809a017a149c04d05250c7e026832a863301343c94317809a13aa184c04d0ee90c1e026876e860b01343ac42f1809a120a175c04d1f710b86026867e85a3013433d42cf809a19e215dc04d0aa90a96026844e852f01341e6428b809a1f72126c04d072106ee02681ba836b01340da42399a6a108c54a413198fa04c4543423383664ef2075c0eb20f108beaea8378844b013417041eb809a1d9202dc05b111506f610f802a836f305460d851309f62d3c9388c18835f01340508934834f0b6c9614185805a02920b9c04d0b4a1b8c36b85f90f262344315415d81c61f82091d457039a105200fd4c72136057409194c7210e007c85090a5037a0e8a00fc123298e4b5400f85208247013409194c72136421c2ab80410c4a189c3c3811302e6428c49a81850b8a001c1124185a10e048c0898a4682e70fec1f78fef02d2427a091d4c72136048c0aed0a307ea4282091c12320ea00ec0ae862f0082250a0aed4c702b9048ea63909b02e6048c00fc04d0046007a0b9d087214a05cc32990a082e74294a63909b210e061484e8123009a421ca6390a50472426c01a90a1037a0fa41ee909f0b72185c7b2956d02e5057684d81239fde0fdc85040df98220d4c5b64089809a0222057c66908f20c62054c8790be101de8de918b1e4246fa036d1bd0b7646ba026c04d036e069c0368ea101a901b6036836d0ed600ac3ad81212a2501b6026806d29b601b41528077009a1d841b4875b1dda02a484b8510815301340d381af09321a4a03bc06d08b60132036c06d00ee3c4a036c04d00da037c783406d83d639d40548f11045e02bc71a8031114a1f643d887d110ae01343348479077e1144951871509a614340a2806d1e1902a60548ead1dd502be42d804c815302a478894dd009902a62eb82ff009a1d6c3b3856100ee3c847894077a97601360268077049a3baa03bc04d09ea39a40ae808f052d0136026808f096a52cc057404da99a50dc27a8077009a0fdc748407780ee0dac18d81eb015216f427a82050fa61e5c119859b06da1b2c2f586510efd01de1269437015207ac11985d70402094c7678ded1cf6048c1458076849b50dc17f824c80ef01dc0288f3a849b02a42eb831e82bb0b446f040a981520934776815d1ec1093615d824d02ba378425a8fcb015d093627a83f700463c040f5820106da093215dc3690ed607ac1008a150152069c0d7836d1e223b8c014828b17f60c941a68f2f169e54342a240a98152057415d424d86e6001ca8940a9859e0aec27a8e3500660bac6f080a9015e3b9c71e824d1e263bac2cf848106110bae27a82d187ee3c02126c24d2a8d0b3e15d84b502ba378416684f507f60fc47868efb0e7a21ca166c00700e1057611e836d059a001c0ae42cd80460db4a8942bb857613d41b483fb1fbe1cf41af42bb9e2200a40f58e1929923b8c14585228547120432f4297896a02ba141c7250e5e0a0a143c5ad10260caa140c4ad1d0909fe378800b0502124413f42818f0a155c28185af04ff002c13f84c50f0a0a0417f82870a5610ca143c73f0e0e10ca140c2450496130411486cb027614dc0058099033253a44c380cb233a43bcaa7919284ff130404c94e90ce507f6256848503fa00741eb4277894a19bc01042758a6e14bc8d8421f896a087a133c5570a6909962cd90a684b312d427f4255896a0a02123c76305a107fe1bf81fe805b0104016423f911a) (ReplayFast.packedGroup 6 0x147476285b102fd02e634d91b303260bbca19840101721474234408b8a5e3b941fe84e2803303740458019013a4f3434d873d02760d0c37c413b8e7a15ac07bc3430a3d03b61978729013a1ccc3a1873d17e217f206ec08b003203b404e93cd0e7a189c31280dd065e044c07b40dd80221a2c18d408b803203740c384f91cd20bfc04e93cd01160d0c177813a8117006406e81870e6213e473480ed05fe00ac04e8011279a001c332808b09b20ecc18d86c504fa1d4c165888e82771a6c3624019803203b406e82ff005602749e6814d02761d5c39988eb02be059414f845f06860a420b2d44d13860a8492f8c1e82bf1d3418d414d813a006473480dd279a1c540a2852f0a6e100428e846906861a6c05c413b813a006406e813b02b623ac39f907f06321c24a7989c3074a161c0a8413b81da027400c80dd279a1c540a2872902e204ec0dd814d02671a6c099414d879e0b44176831a827700645f8809d0032044c06e93cd0e2a0514099c1970686043e8c091bf21160a9c8d2401981da0374015809d00224f343c386270c4a002c9e48019020e1ca40858113009a0542085c18b098d041e015800b27920274200878702b623ac0cc907f29e60b042a983ab06da4cd437d8748803300ac00593c9013a001c3c38e6901ba4f3439e81210226190432194470032512428240ed8056092c3c280dd013a00449e680ed0226041c3138625005e22bc0d7832f030d041e04e869b01d9040e0aa80b9237a46fc87b908b25861664018810f230103b63c286e1063200ac18a80dd013a4f3438a814501da18b42d78343234a02e48df908b054e27c2076c0ed0dc2037404e93cd005e061c19780f7809a1904a24851e81db1b8404e93cd08be0bfc27c83090d8a18d4351809501da00bc32086f3204903b61a1865b06861c3a06ec02b01ba0e8442d809d279a4f4c12887bf2a32002c09d83430d86468407b40dd813a1efc9e6865506361a1408340d1800e245205cd0f721160fe48df40b58b0202d41cc908f134502d620780290659027604e932d2b5603440e9809d01aa02d405d93cd017214bc29b83e104be044c3e283088173074c04e80d5016a00ac033932d052e1bbc60f80d1017202ec52f802301ba0c1407694bd24e20d92076c13301fa078c2078d410cfa256436782ab234103460e9809d01aa02d405c802b00ce4cb414b8a5f01ba034493082af06b60124182867d1e92253407e40d18a6e0e5204ec0d1013903a604c85a52b8e11740f5409d83a600ac032809b013a01041ff828b113a087c9e680e910aa14dc26440e983a600ac04d804101ba0ffc35682a500ca02741458519043e4f341a4817d298e1ce403c84a3031a1d4206ec1d300824f3406e80e9005627d4081816502fa019405d809b013a074c356828b054a1a3408580ec8207019405d809b013a074c2ab821f113a0a2c42a868d0a5e03b696c86290b0653a2074d3cd0f65037606a80bb0f650316014860c8103387c01485fc809b190402094311895010e391804c805f01044ab40038006010c01785a70b8e1ba4301800709d9000e04080c501d200bc00180430da21bac24484ad0999010e02186888007010c34480dd005e016437a88090bf60914001871f0e2206a4a7c820481d31bfc06e80370e3603140408043005e1a2437a80590206000c3b987d110ae06a43688489095a0a0471c80e901da0bac035410381ba00ac017849b27a60aa4081809b043d0206a5980dc80f701ec39c80810aae21e203dc567280e01ea040c1d70e46093203dc8790b4e571c0a68594808700bc2d680430da2061438e807b0786020438d407b80f61e5444a80dd006e00bc02186d10912061438e839d0a92151c040871b0b7608f498b86cb29c6057c6a38d4504b64f34052415f805e122433a80dd29c63d2c39c87130aae0fbc23e86d50006020c41680e5111a18f2040c02f09121e6a03dc1850e3a00bc03d816903bd010e06e808100860a54017408181021c720aec4ed0b4e1ba406bc0070c050206040846f08ee035c0ed8859105e057a06bc00301ba00bc380815d0e2502062a4854b010257fc22680d700060afc017408190b220bc040815f82d201ec06e802f0e361ba47f180231c5a126c0af408181022164417807b005e077e3888fe30e3506a623b95fe81bb06a436881f503be00bc0018e250e02127c06285490a960374337845310c21f6ca68802f0dd21bac38d86ff25a6011437a41f583ea1b440d4c0c5071606a4062802f0dca07f41f886d483fb185c97d801d091907d637280c5005e11dcaff885d104e16b40ef873707e21b54a6f8617008200440fa871b1c661a24a1894ef00b223dc179831f0ac6529a0fac7370926198c33086e906d5077e062838b035104e6294813903aa06020edc66f01ba2a5a0c2d4bb005d02061e180811c65053630a824c80f715342a583ae805f0534017807b0dca1b541f8871c829b01ec01786e50daa0fcc74e8712805f01ec35a86e5005e0316a63871c805f185c0c2871b03be0fec38987270e621cf42ab84df005e11d40a686d10a3a1384167864107bd00be0178617018a1a240ed87d703ea1bd42d894ef00b20bca0efc02f0c2e0fec38986311c9616c437a814d018a1a2438f81db0fae3cc20a6c48108ea000c0a686d083b7217422581da830b185c3cc861707f6)) (q (ReplayFast.packedGroup 6 0xb3400783010d7a1494480812481cb175c32c4043916e189431385850086136a06ec19503d50336323864b0512103c2f886c10b5a398a064c0f3161902fe0798b6c8147014c02a834c813b08dc0f6408b99ae0c740978b6c81131934aa040638eae1d8c18c94c2808f1d7435d8372808b002c725403f8a5a0b7c3cf81d909ce06d2017c03111c61f643d887d110ae0efc131850d2545007601c93d3071a040200cc78f0241003e015800f0e6e1ce400c80452966061a00cc089007e0064031808b001e027400893cd014600bc00e800b074a011a017c7230e5a00bc0b980c90d7a089200ec5ad0d5202f433a832102260072051c0890032018c045800f013a4f3401783a5293e1a7402340898032003c39c8737013a022201fc019001e1ce439b809d007e02260d9825911d500fe00c8063001e1ce439b809d00224cd414f808910ee05ac01f83068033003c39c873724c2028c05f8763053e027400787370e72061c9308019017d03261298057092d006633887630b5a1c8c39680c909360064354951904a6176c24b40c98ce21d8c2d6872d00221b6c35481cb0636002c0d1874d0c2e097a05fc00f279a02fc34a8128817f003c391872d03760c6439c8737030e028c3f88f2b24ca16b404e80110b2a21e42e6825329165352051c00f0e721cdc0c385ad0e461cb404e80110145022e00785ad0e721c8c3968737013a0044045818704fa028e30c80a30cee20e437381a3019250c457b40a38c32003c39c87230e5a02740088c1f0d6609bc05181bb10ee173a051c6190b5a1d8c338822f0dcd022e014800f0b5a1ce404e8011279a018c045803f2af60334272840104b2028c0d9811f01ba12ec3b1851b0836189405f40cd801e022c04e803f0b5a1c8c39682590146037417680cc81bb08c400585ce819b004435e868b05ea18941708252817f49641f6408b80c600a400785ad0e721cdc04e93cd11d600bc91880e112160fb2044c5ad11d648c414f4063801e16b4391872d013a0044a2689c30c3213f460f86770dce08ac10b80c910d9000e001879c808f10dc34c401d836e1b1200cc24d066d003e04580190056027400893cd008e14dc007951302261e1c06386270c4a1c9c085400f808e003c24e80470a6e13e4045809d279a007463e8c15150e33c4055809508721e0c066401d801e3b14023800f02f205ec297808b013a4f3400e80bf01ba162c044806304d609f2044c58b001e038c023816f01161fc416583710111037629b8f270fe2173ca2540bf813a4f3460f875300c7306c60c8a6b181e305c21c8790803b011c007816f02f205ec29b84f90116006404e93cd003a018c60f92a705e206cc182827d183629ac21c8ebb2b422b7a031d3cd1e4e49a438487f1050a0a641d8401d803a011c00785370a5e022c2c587030d7e1a0c03187f10b9e09b2031c179277204740b1808704bd0076023800f02de05e40bd85370a5e13e4045809d00224f3424780e504ea162c2be8c1f04d6500413e87790072177c178400f808e14dc29784f9011602749e680632a26147405f80dd08d2003c00e8401072a17d206ed3ad211902fe6798c7d182a2a1c67880950885018e00c802b018e011c29b82ac808f022c00c802b013a00449e68047286e018c3c380c7000e189c005825300ae02fc19a83690e2e190403b8393211e0f5205fc107030d018e04e808b2a264f34031856b1d4203da031c047013a022ca898063211e02fc9509271102a30546778e77026102fe023809d0116544ca1b91db005608a49e68715028a0a3c560810e80c71fc41ad944d030d017e3778218808f022c023801900560374031873302c205dc0b687291d8a040c129828d074e03b402f809d00224f3436382f5036a02fc07e84ca8207018c394873301ba011c04e80110b4a0aec1599231065e0de435d86b70c2e08fa031c19901ba0064015809d0206018c2d285c703f60342031c063020710642099261007e55ea031cec504a6018c9e940dd813a022c0239513279a03743f8944d039a496428f40dd81164fe404e80472a2600ac11493cd0e2a147492c91bf01ba11b47628f2721ee46042d087a911621f6c0f783ed02ee19f206ed3cd008e0274045951324b246ec9fc915d237e3d248d2847b1d8a39dc87b828704f63052023c02b0f0e011c0904081aa5e094a023c0190056031c9e687170332013432086270016011c0bb80810a3d022e0458019005603743b187570c86191c0cc813302061d0445c821304f214ec17b410381ba0064089864d0c8602749e68103198649648c541038c6a117c2f885d724b2067c8c540dd8116006408180dd0f0e04cc01580c7013a00449e6800b130e085c08d84ca82671c243d641038116006401589b50426056c1ad898681bb006404e93cd01ba0d241ad810319864d5c92c918b005210b415c865c820703741ad808b005602749e68715028a0cbc4c386bb0d721adc10a8dfd06860cecaec8133027616c49e9869b020504ee045809d068a06b40d2813b26820602099c35b130e022c04e93cd0e2a05140e485a5053e06b40d2813b030213dc099413b82ee0e5c04840dd8132022c0ad8019005602749e680dd03f617fc03740dd99861a6c1a1918a811700ac04587870173190c090408b81164a0439e85370a5e02749e68715028a496405c94b30132) (q (ReplayFast.packedGroup 6 0x20a407891af1c6611b42af8c588097460416e820105fe0364114804b04a643dc0188329237e52ec034c2dd234a2e1c3e8927b0ff616fc3a391af0eda46e2025c24f237a175c17f820104a6460402591bf054601248d2404b8bae0bfc1008253009601a48c082dd045252ec24991a5104246bc1f58cba809716d403482412266092c8c5824f045200ec23694bb234a11dc8dc86750e76542c8d291bd0b36460416e80d90b7a012c44a85ef23420164a7584ad00d6172c77b8e39082e1322025d1810b7a49ec3fd85bf0f0208340f091af00960a2419184dd095a54041cf4069a3020904899824f237a092c8c580f100ee01a4a5d8c5880d3092c8c5824f237a0904899918100ee16d48dd82dd03c601a403e8b45197633142628515197d01f6899918b23020b7406c8aad0d4a0dd43338675198a0b148dc94bb100608848d287b10a1a1352034d1332316460416e807d297646940198069091246e433782210a164be2034c33900ea50f40c4806880fb2d1434e8cba80ef03c48df81550cbd01be39180c880cf01840328cc30e6e1cf42ab80c70a3a02a418486bb003e003c55494b714761a6c3db844100ce169407288bf115203ac40f82e9271d019e1638e9d1bfa4682032c01f00c21cf439b800f00ca16942d883a7014a29fca18944b04fa02f2032c061001e007c39e873100ca186429280a5017a50dc13e40658c5a0184007801f0e7a155c39887270e6e001c31380430c4a0294253811327a202f404a80f680c7169406b4061801e018403180650a6214ac04540659d3a018403387310e6e0984037851d00c61cf439b838900ee01942b8820708d20c3a03bc73d0e6e0e24031861725b23ae43fc847e80c3019c03187310e6e023c03095f1001e119474e807709a215942b6861714b2035203bc063001e01f2030c00f00ee01fc03387310e6e0184130407f80c601f6298852b01be10ca03bc993099901be312873d00ce155c02186270082018c00780a508ca292480d40678e621c9c15d85a501ae07ac330923080c71cc4393806300ce169408c406780ce14c49d6873d279a1cdc1c487310e4e30e414994eb29d24f9c2b284b3036219042088df10ab9019e39887271d3a30e414993e700ce026403187370e2a01bc2d785b1187253ac268846d05ce0d648f691eb23a6479c88385e7071e0efa037c51d01321cf42ab92310c5a0c2430b8105047d019e031873d0aae1cc439386270c4a292403386410316131c2488c3905620ed4a74406780b6462a031c06700c2018a033c7270e7a155c39b81eb0152198428e40638e6e01bc3e2849100cd018639b8531275a0184031806f00cf292c61c40638e7a155c39380630cc20372031c06303d5018639e93cd0aae019c03080a508ca40bc5be84732456406a033c531275a1cf49e687370712130c3c285f1074e159419e836300ca1f9c104857080cb30f45c283531271018639b87270e7a155c020851d015207aa00fc02b00ca019c020802d298e18bc00780610f1201dc9ee826704b64d9c185873705d2055c00f83d1005212a203bc0ad00e5018603b83a105fe00b4a1b807d00fe09f4030407f80fe01dca63807d06364cb401680410c5e003c1ae873d0e6612e419887170bf901fe03e932d00ee02d4020862f001e531c016851d0056019403385590d3a01fc39e85f3097101fe34e800f04ce0ba413f407d80ee02d4020862f001e00ac03380a701a60cac03e85590982260203ec0410c5e003c015806701a60cac6908077816a11b4020862f001e0264a63802d286e00ac11480650046019c16380cd0112089c03b810d00fe029c03e93e701dd01fe020862f099e1b1c03f410d80ee02d40158023058e0334020862f298e00b4a1b8427017a111c2188029001e19f41f6892d04e61ce4257832e80ef01040158023058e02d406687630e2e08c40868427088e10c403b410d816a00ac01182c7019a1c5c8c5802b016a008c16380cd286e531c2368717045204341164089805608a4011821307fa4e1c0448cc301df016c61c811a819b010404c862f005a00ac032802301de1a740b38226816b010404c802d0056019401180b5058e13440778227019a4e1a077c62f0d7a08c41d340b589a200b41d0945d00821474a63862f001e156405a82d301de1b6c11840ef86ba0e84a2e82ff00e60104327877f00c245541e88c7d04ae332205ac0410c5e003c03994c7005a1474015806500ce03ac384812b0e721cf405380b511061ab419f80ef03a201e434b862104bd01ee03d88cd0d2a0d5a08dc30d03f1046615d80d6821f566c604410b8852068454984210745041e8dc91bf21ee00bc84540838c764b64015808300ca04f2081c327074e0c02041c4f309e21d7c04187cf0f55040630c8b69001618b206bc0d70c1103b60148d1481931cb40dd40a1814206ea001c003109902fe317804108ca04b2022c0bf01922b22009c2cd001e004c02280ed017a0d7c1a58029233e3c848ce40f7a55e0d62076c13701ee004c07682ff059a003c514854102324fbc05e8029058e086c72580fd10c60e0c02093d1017a02540148103298e0402081c04127a2004416c8463088d040612f958102a103f6a2681cd0dce16bc12f40f78026330a022c01301da003c35380452871004e0078e4b059a010400882ff002503b617f83270f16) (ReplayFast.packedGroup 6 0x1f631686170c5e02549e680a50aae026422e861d275a097c31780950aae026422e861d275a22fc015951324561aac09f8037048618bc9e680a5117e025413e87890aae026422e923103761b8403e40958c5e18b445f92310f124f3439e86170632188c2b480a5034a1b841d287e50006025425f810a812b0e949d68e0c803b16bc00e93cd0a6252840d283a5014a17f200ec02b010e14749e6853106ba04042d783db273a195400e860a810f1874384853103324f343c4802b014a02542d780870636029c1098986814f544c07f402f805e419a043c2e90e12080a041c7050e06178c3d1406d8f1e01b2035c0070097008c00885a5246203a201dc57b0b16185c1a04037804e515c00f80c90dee190420c80a70c2e021c01b91a12b7a03d40418771080e22840c74037803e009ca2b80c90c821064029806b0076102409180b5009600da053c02728ae029c8d04027804e4682025c0b70175009e025811301ea009c61c80130096044c3328787003e00cc059802900be2a940638b4f029e0d9c339404b8096032600f95132341031e05a898a8097012c8d040bb870e0f1c0ba4037881202d401b4027804e4682059d0b7083a02ca05ac01f12ad02ce85b90a9078a42ca01bc941059209ec17e40278166012c0599457080a00ac1d080410e2e28a41aa820b25264aac32a9431004e134426781b30466186401b958508aa0f9c04840b38efe02c60208718815f10ec9e8403f89a20ddc01f84a2803b195400e40ad8052043c1b786390b2502a67f6902b0902407a04dc1770aae164404d81bc812f0d0c0014027804e085415e407d85fe3074535835900fa3042023c097008d029e04b80ec805f11c401740a3886a068204ec0290139025e18187a4812b155c281408f8eba079a045c0290eed02261818142810700a45844033805a00ac201800f27a6015c1638007072100b6015885b04960be41d093d3002a014c0168591101a0e3400782ff0c5e4a4c01995bd105a017c7064033a89609f4078803301da2c240658431106901feaf58a79012e296a03ec441022d01ee1af800f06b901dea6f809080db016c001406986061dfa031c3430dee512202fc113003200aa027c0291821012e181869a808f00a4a8a8af0807b1e146fe8047038e57c2002c7fb24f60b7411a8e59000a1e02001c04f000608f417c802b237a092c87b859d007a012c03186eb00be46e4a9090f7211646ec9cf815102a63b1c8cc405f809e000c11e82f90056092c87b803d0096018c244805e80c746948de908b237e00048d089f880bf00f4001823d05f246f4027908b0056092c87b804b234a27e48d094eb000207cc8df404b807a4694001804f211611b424091bf0dd61334001823d0056092c87b804f211600c417c91bd007a469445287d10f2a11dc8dc83a12266129425691af23420eb201ec03d2c0600f4ac98003047a013c845802b049643dca5d91bf11c61f5c44987d110ae0be48de859d2372041c05784912375000e00194dd000652ec8df804b21ee1684027908b231600f48de87730d9a1f5c449850f2b2646e2025c04900074694027908b009650dc001404f803e00e40359519005a1264019c5910bf900b624a80a28007462c0018021801e004c317400380060e2c010802b1c0600e429e802d0066054430b8082806712542c785c080070e2c010825d039e46f487b8035231617f400191a100da4d4424a90f702f6004c177855f2ac607c2016c38b0042000c12e4021839e008484540039bfa12cc2e9956d2bd2079402c803927a602ec016861b00be14642ea82550bf900061d091a5090200cc2cf823d0002013c00182c321ed000e45287d7112652bc2878002809f0004a60400393e246e2000d1330b7a175c11e91a5090200cc16d806321ee229401087d10fb20bfc93d87b104220834002804f0162000407c81bf0006051c0a4814b204a466413991ba80c708f489991a509020b6c41091af058601642eb956f10a2027c08a858914bd012e17c8063005608a42fc824f0095018e0318069005646948dc847701e208a4003824f020e02cc8dd4069859a01ea031cfcb047a43dc8d282f923161db48d78b8700961f442e4927b226601a42df81a72301012e8d290f7231605748df8b870fa2215c03b91af00c646e493d802307a600ac32a9133009616fc34087ae80c72e1c3eb88930b46143c365806280ef06743b684a5103646e2010c07721ee46945c387d7112601f48df80f100fe1b2c010846d18b211dc8dc86751e95008636591a5170e1f4442b85a313f24684a7594e92372129406d939f089a008428586672376124c7a5407fa1ee46945c387d7112646f403e91bf0fa61e5c3e888570b4606aca7594e92372129406d8477089a008471785730a1617ac8dd86510926157a03ed1bd2316469487b85a30d9a143c0d594eb237101de8de918b21ee46945c387d71126168c01985b900ee46fc36683b709020d3c3288715280d01de03b85d304b901de8de90f7234a2e1c3ec8829035646bc3658e3308da0ce2025d0f723020bfc07891a50452012c5c391330fb2092441491bd00ee174c0d591af0d961b3471991bf08da3164141855a80ef46f487b91a5170e1f4c3cb87d110ae0bfc03e81ab235e1b3413291bf0ca201da03ed4eb1bfa09dc8dc4077a37a43dc8d28b870fb2)))) (q (q (ReplayFast.packedGroup 5 0x10c9e9800b011e0c947f482fb1c721c9c3918111095a07dc03c8074803300dc027400d90b600ac0068241000600a400e8b4f0002474c0118027183a006418181c30159006601080190056000404040278042010401940238032000c015800d0452044c01480f500461b2c88d921f006e483c2dd86488047015c00081130ba600f43174021a236000c014801d169e00640068113215a00c401086cb01ea011c07980231bfa13040448a728047487c01b8347241d00860148001017a474a00ec0010042474a00dc0150d3500660158249001b000c01581130032093c00d829d054206940d980c1010a000498182890046004488d91410452000c8e99497241e373c3f1927b10021f4404e90ad0072003442991c50fea486a00dc0030056006400380232a2500660158001058d005e0579444802b0104034400d81c61bbc1c2829a8003005c00c800f1d9a392c000801b01f90006a6380010032006c00b800d008229ac6088435001e010417f801c8003006400680410002026c00a93d28003003402089570032003c7258ecd008a39a400d802b001a001c02082290bd2022c06282710902009c09383c70001009e0f486b0803b2fdc6108a6b0156033a00dc0170162003200bc019001e3b3400d8017001a190c015800707420a8402e80b900da009c027401b80561d2c199800c802f00343218017043a010491a4017801a57d401540158056005c18a82db0f6a014c00682452526016402a80150082092c00c800705fe512c00e802d080e006c34b818700c60d2433e803704d1007600c800f06fa392c0069293289600ac00382292b7a075402f882d0a120b5c0ff807b069600743089154808b00340208011287205046434017801a01040168053005609149498055002a092c00c944b002e07542848139063601ec26284c30321005e00b8019001e392c16a801500a6003401582452526512c020824b000e0bfc02285411065011603d827d03810066006802b0032002c9d6878700e6010405280070242190408988370006119411c80451fd90066a63801900a20d9c10185c304060bfc014813511b101461cd800c8033003401580190226531c00395bd106e11ac1b380be801b003400f869b012d00768ca912f22fa46748cf80510b7607743c0866b0b320c4a006c00d0b5a18bc00f801d00fa1314043407d801a16b4317801d003e16bc1c493cd014a01cc34d8a530152055a00ec00d0b5e18bc9e6801f014a0074089873d0bf90076006862f065e007c2d6802b048a1b8432a801d048e12aa006c01f012a18bc9e680a50c5a185c3c488bf00fa1cdc2b485fb034a0e9400680491c19) (q (ReplayFast.packedGroup 4 0xbfc81b800d200641ac43580048017002c1c5862f01c21cdc048400d80563f2c005838b04960034009401580d601c2006c183006e01640018015013d0016005906d0b3e0e2c01a87a704764e143e887d70fa641644498797001a0ddca7584ad201615e42c285b9000a44ac2f5902d1fe619442338481090a0d3c38a8076801b41b4005838b20ce0adc7d2400b8016413c006804920050036836800d1fe6413c9d6823d209e1244243802f20d1002ea5d904e801318bc003c2cd298e001c01b800b0f1e00243328041014a0134027825e80130104008800b0bca0dfc9e68e4b261a1e3c46094c7000e00dc02786552862002423486970dee066a005c0211c960104005800700c6004476681b900b600ec3cc86410832030c25894570002007411385dd080d0086005800700b6190402080630962004401d86270f0e1c1c050401d8082027a009c04f0005002ea6380070006013c1668036800f010400080072bd2525c17240078056001c32080f50082002c4ab837d0002002c020805927a600ac00e83770ba655b4a6380072b7a19042a080f502b250c401f84a30d2e14fc0098570803b00ac003804100b2000404f400b803a190431380410022000402c802b000e002c158804312320424266401da98e1e1c02080110002525c02c802b12ae) (ReplayFast.packedGroup 3 0x182001c003000e0e040098cda8007001c00d8002800b00240038001001e00b400c851d003e00cc068800d0052044c0278005183a2d3c01880392bd6145c0e285e105c62e2c9238639003a01941b0945700410066000802d002a0b1c003801f07721aec6fe94c7003100b6003801f000e00b2009c0a30842004a00fc01f012d005e00f8016802300440414039803e01fa01bc01f01cd00d600f86548067007c1a14031803e024a017c01f080500b600f8a66804f00444534023803e50c2010c01f14d1007600f8a708027007c5494011803e0042006c01f0149002e24980070abd00160038005000240da002c04b0016))) (q (ReplayFast.packedGroup 2 0x515c32688d509de12fc259831680171cf4393800b00260074008801b0041003e004800f00520014a63800d04be17f431986170e7a023400c827c800f001c00b4027800e00da010c2ff02050046000802b003e1e14008801d0e7d007e36c8003004e01ba00ec00100cd006e00383508033001c26b40138002) (q (ReplayFast.packedGroup 1 0x4f3400094c70016003401780030e72007c07d8311000e0092001c035004650dc00a87890002002c001800f04ba015c00885d1004d00461fe857f2502) (ReplayFast.packedGroup 0 0x280090f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34957 : (runProg 6 (evenMask 217) (s34957,get4 s34957 0) p34957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z6909,(R u1 Z3 1)⟩,⟨Z917,Z4634,(R Z7705 u104 104),Z917⟩,⟨Z1977,(R Z5320 u86 86),Z1977,Z1977⟩,⟨Z2691,Z6068,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7067,(R u65 Z226 65)⟩,⟨Z1088,Z4811,Z1088,Z1088⟩,⟨Z2156,(R (R Z5427 u26 26) u90 90),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6195,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4044,Z7227,(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1399 32),(R Z4960 u76 76),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2352,(R (R Z5582 u26 26) u90 90),Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R (R Z6374 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,Z4324,(R (R Z7494 u88 88) u104 104),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5135,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z5831,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6558,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z6950 u88 88),(R u65 Z30 65)⟩,⟨Z965,Z4684,(R Z7753 u104 104),Z965⟩,⟨(R u38 Z2033 38),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2744 113),Z6099,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3828,(R Z7121 u104 104),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),Z4876,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z5485,Z2182,Z2182⟩,⟨Z3008,Z6222,Z3008,Z3008⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4116 u76 76),Z7254,(R (R Z587 u4 4) u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5014 u76 76) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z5640,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3203 u54 54),Z6414,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4392 u26 26) u90 90),(R Z7522 u88 88),(R u79 Z742 79)⟩,⟨Z1771,Z5186,Z1771,Z1771⟩,⟨(R u49 Z2550 49),Z5855,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z6598,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z6984,(R u65 Z67 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4737 u26 26) u76 76) u90 90),Z7814,(R u68 Z999 68)⟩,⟨Z2049,(R (R Z5377 u86 86) u100 100),Z2049,Z2049⟩,⟨(R u127 Z2840 127),Z6127,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R Z7157 u104 104),(R u79 Z343 79)⟩,⟨Z1248,Z4898,Z1248,Z1248⟩,⟨(R u108 Z2271 108),(R (R Z5518 u26 26) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3057 127),Z6272,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4192 u86 86),(R Z7355 u104 104),(R u79 Z659 79)⟩,⟨Z1495,(R Z5052 u76 76),Z1495,Z1495⟩,⟨(R Z2399 u102 102),(R Z5767 u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3232 63),(R Z6467 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4440,(R Z7556 u88 88),(R u15 Z760 15)⟩,⟨Z1819,Z5209,Z1819,Z1819⟩,⟨Z2619,Z5911,Z2619,Z2619⟩,⟨Z3451,(R Z6632 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,Z7010,(R u65 Z129 65)⟩,⟨Z1045,(R (R Z4770 u26 26) u90 90),Z1045,Z1045⟩,⟨Z2125,(R Z5406 u86 86),Z2125,Z2125⟩,⟨(R u118 Z2886 118),Z6155,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3992,Z7192,(R u65 Z437 65)⟩,⟨Z1356,(R (R Z4939 u76 76) u86 86),Z1356,Z1356⟩,⟨Z2326,(R (R Z5559 u26 26) u90 90),Z2326,Z2326⟩,⟨(R u108 Z3107 108),Z6335,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z703,(R Z4288 u86 86),(R Z7410 u88 88),Z703⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5088 u26 26) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),(R Z5785 u100 100),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3256 127),Z6522,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4504,Z7657,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z5243,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2664,(R Z6046 u88 88),Z2664,Z2664⟩,⟨Z3501,Z6691,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z6921,(R u1 Z18 1)⟩,⟨Z934,Z4648,(R Z7717 u104 104),Z934⟩,⟨Z2002,(R Z5325 u86 86),Z2002,Z2002⟩,⟨(R Z2697 u100 100),(R Z6075 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z7085 u88 88),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z4822 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2165 108),Z5436,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2977,Z6200,Z2977,Z2977⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7235,(R Z510 u90 90)⟩,⟨Z1403,(R Z4965 u76 76),Z1403,Z1403⟩,⟨(R u38 Z2356 38),Z5591,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3154 127),(R Z6379 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z723,Z4344,(R Z7504 u88 88),Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5152 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z5836,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z6567,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z6956 u88 88),Z35⟩,⟨Z970,Z4698,Z7765,Z970⟩,⟨Z2037,(R Z5346 u86 86),Z2037,Z2037⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6104,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3832,Z7128,(R (R Z299 u86 86) u102 102)⟩,⟨(R u32 Z1190 32),Z4883,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2212 u44 44),Z5490,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3015 u90 90),Z6232,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4132,(R Z7275 u104 104),(R (R Z591 u4 4) u44 44)⟩,⟨Z1464,(R (R Z5018 u76 76) u100 100),Z1464,Z1464⟩,⟨Z2378,(R Z5666 u100 100),Z2378,Z2378⟩,⟨(R u118 Z3212 118),(R Z6423 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4402 u26 26) u90 90),(R Z7527 u88 88),(R u79 Z746 79)⟩,⟨Z1786,(R (R (R Z5194 u26 26) u86 86) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2570 113),Z5860,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z6604 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,Z6991,(R u65 Z71 65)⟩,⟨(R u68 Z1006 68),(R Z4745 u76 76),(R Z7831 u104 104),(R u68 Z1006 68)⟩,⟨Z2084,(R (R Z5381 u86 86) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6134,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z369,Z3876,Z7169,Z369⟩,⟨Z1273,(R (R Z4911 u76 76) u100 100),Z1273,Z1273⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5525 u26 26) u90 90),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3068,Z6292,Z3068,Z3068⟩⟩,⟨⟨Z677,(R Z4254 u86 86),Z7367,Z677⟩,⟨Z1500,Z5066,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5771 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6478,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4456,Z7635,(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5219,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2624 113),Z5939,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z6643 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3719,(R Z7018 u104 104),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1070 u86 86),(R Z4784 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2134,(R Z5411 u86 86),Z2134,Z2134⟩,⟨(R u49 Z2920 49),Z6166,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,Z7199,(R u65 Z447 65)⟩,⟨Z1370,(R (R Z4945 u76 76) u86 86),Z1370,Z1370⟩,⟨Z2331,(R (R Z5563 u26 26) u90 90),Z2331,Z2331⟩,⟨(R u108 Z3111 108),(R Z6352 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z707,(R Z4296 u86 86),Z7435,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5102 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u104 104),Z5819,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3260 127),Z6536,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4562 u100 100),(R Z7669 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1925 38),(R Z5273 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2668,Z6051,Z2668,Z2668⟩,⟨Z3519,Z6706,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z6935,(R u65 Z22 65)⟩,⟨Z941,Z4660,Z7740,Z941⟩,⟨Z2022,(R (R (R (R Z5330 u26 26) u86 86) u90 90) u100 100),Z2022,Z2022⟩,⟨(R u49 Z2719 49),Z6080,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3774,(R Z7094 u88 88),Z261⟩,⟨(R Z1153 u31 31),Z4835,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2173 108),Z5447,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2990 u26 26),(R Z6206 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4084 u76 76) u100 100),Z7240,(R u15 Z519 15)⟩,⟨(R u32 Z1413 32),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2360,(R Z5611 u100 100),Z2360,Z2360⟩,⟨(R u127 Z3165 127),(R Z6390 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4361,(R Z7511 u88 88),(R u15 Z730 15)⟩,⟨Z1736,(R Z5156 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2537 113),Z5843,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u96 96),(R Z6575 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z6972,(R u1 Z43 1)⟩,⟨Z975,Z4710,(R Z7779 u104 104),Z975⟩,⟨(R u38 Z2041 38),(R (R Z5353 u86 86) u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6110,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3849,Z7133,(R u15 Z317 15)⟩,⟨(R u32 Z1196 32),Z4889,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2219 108),Z5506,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3024 63),Z6250,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4152 u100 100),(R Z7310 u88 88),(R u15 Z634 15)⟩,⟨Z1480,(R Z5031 u76 76),Z1480,Z1480⟩,⟨Z2386,Z5693,Z2386,Z2386⟩,⟨(R u118 Z3217 118),Z6446,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4410 u26 26) u90 90),(R Z7536 u88 88),(R u79 Z750 79)⟩,⟨Z1808,(R Z5200 u86 86),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5869,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3418,Z6616,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,Z6995,(R u1 Z104 1)⟩,⟨(R u68 Z1016 68),(R Z4752 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2108,(R Z5395 u86 86),Z2108,Z2108⟩,⟨Z2859,Z6140,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z380 68),Z3881,Z7176,(R u68 Z380 68)⟩,⟨(R Z1282 u90 90),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3094 u44 44),Z6306,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z689,(R Z4262 u86 86),Z7387,Z689⟩,⟨Z1510,(R Z5075 u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5775 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6494,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4468,Z7644,(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1873 38),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2635 113),Z6031,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R Z6652 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3735,Z7033,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1075,(R Z4791 u86 86),Z1075,Z1075⟩,⟨Z2142,(R Z5415 u86 86),Z2142,Z2142⟩,⟨(R u113 Z2940 113),Z6172,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z4020,(R Z7205 u88 88),Z459⟩,⟨Z1382,(R (R Z4949 u76 76) u86 86),Z1382,Z1382⟩,⟨Z2343,(R (R Z5568 u26 26) u90 90),Z2343,Z2343⟩,⟨(R u108 Z3117 108),(R Z6362 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z711,(R Z4304 u86 86),Z7444,Z711⟩,⟨(R u32 Z1621 32),(R (R Z5108 u26 26) u90 90),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u49 Z2514 49),Z5823,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z6543 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z887,(R Z4574 u100 100),Z7688,Z887⟩,⟨(R u38 Z1931 38),Z5295,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2672,Z6058,Z2672,Z2672⟩,⟨Z3531,Z6891,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,Z6943,(R u65 Z26 65)⟩,⟨Z951,Z4672,Z7747,Z951⟩,⟨(R Z2028 u104 104),(R (R (R Z5335 u26 26) u86 86) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6090,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z268,Z3797,Z7117,Z268⟩,⟨Z1171,(R Z4863 u100 100),Z1171,Z1171⟩,⟨(R u108 Z2177 108),(R Z5471 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2997,Z6211,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z555 79),(R Z4100 u76 76),Z7249,(R u79 Z555 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z4987 u76 76),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2364,Z5626,Z2364,Z2364⟩,⟨Z3196,Z6406,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4374 u26 26) u90 90),(R (R Z7515 u88 88) u104 104),(R u15 Z735 15)⟩,⟨(R Z1762 u100 100),Z5169,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),Z5850,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6587,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3661,Z6978,(R u68 (R u65 Z63 65) 68)⟩,⟨Z983,Z4732,(R Z7799 u104 104),Z983⟩,⟨(R u38 Z2045 38),(R Z5360 u86 86),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2815 63),Z6118,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,Z7142,(R u79 Z334 79)⟩,⟨(R u32 Z1202 32),Z4893,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2229,(R (R Z5513 u26 26) u90 90),Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z6260,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4172,Z7334,(R u79 Z648 79)⟩,⟨Z1490,(R Z5038 u76 76),Z1490,Z1490⟩,⟨(R Z2395 u102 102),(R Z5763 u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u118 Z3221 118),Z6456,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4418 u26 26) u90 90),(R (R Z7546 u88 88) u104 104),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),(R Z5205 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,Z5887,Z2594,Z2594⟩,⟨Z3434,Z6627,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3699,(R Z7002 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1031,Z4762,Z1031,Z1031⟩,⟨Z2113,(R Z5400 u86 86),Z2113,Z2113⟩,⟨(R Z2882 u54 54),Z6146,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),Z3978,Z7185,(R u1 Z414 1)⟩,⟨Z1287,(R Z4933 u76 76),Z1287,Z1287⟩,⟨Z2316,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2316,Z2316⟩,⟨(R u108 Z3100 108),(R Z6322 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z695,(R (R Z4274 u86 86) u100 100),(R Z7402 u88 88),Z695⟩,⟨Z1520,(R Z5083 u86 86),Z1520,Z1520⟩,⟨(R Z2475 u44 44),(R Z5780 u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6507 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4494,Z7649,(R (R Z810 u76 76) u96 96)⟩,⟨Z1911,(R (R Z5232 u26 26) u90 90),Z1911,Z1911⟩,⟨Z2652,Z6036,Z2652,Z2652⟩,⟨Z3495,Z6663,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3749,Z7047,(R u1 Z206 1)⟩,⟨Z1081,(R Z4797 u86 86),Z1081,Z1081⟩,⟨Z2146,(R (R (R Z5421 u26 26) u90 90) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6184,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4034,(R Z7212 u88 88),(R Z484 u26 26)⟩,⟨Z1390,(R Z4953 u76 76),Z1390,Z1390⟩,⟨Z2348,(R (R Z5577 u26 26) u90 90),Z2348,Z2348⟩,⟨(R u63 Z3126 63),(R Z6367 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z715,(R (R Z4314 u26 26) u90 90),Z7458,Z715⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5114 u26 26) u90 90),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2525 113),Z5827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6548,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4582 u100 100),Z7694,(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z1939 38),(R Z5314 u86 86),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2682,Z6063,Z2682,Z2682⟩,⟨Z3547,Z6905,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z6910 u104 104),(R u1 Z5 1)⟩,⟨Z922,Z4636,Z7708,Z922⟩,⟨Z1978,(R Z5322 u86 86),Z1978,Z1978⟩,⟨(R Z2694 u100 100),Z6070,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7068 u88 88),(R u65 Z227 65)⟩,⟨Z1090,(R (R Z4813 u26 26) u90 90),Z1090,Z1090⟩,⟨(R Z2157 u44 44),(R (R Z5428 u26 26) u90 90),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2961,Z6196,Z2961,Z2961⟩⟩,⟨⟨(R Z507 u76 76),Z4048,Z7228,(R Z507 u76 76)⟩,⟨(R u32 Z1400 32),(R Z4961 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u38 Z2353 38),(R (R Z5583 u26 26) u90 90),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3151 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,(R Z4332 u100 100),(R Z7501 u88 88),Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5149 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z5832,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6559,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z6951 u88 88),(R u65 Z31 65)⟩,⟨Z966,Z4692,Z7755,Z966⟩,⟨(R u38 Z2034 38),(R (R Z5342 u86 86) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2745 113),Z6100,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3829,Z7124,(R (R Z296 u86 86) u102 102)⟩,⟨(R u32 Z1184 32),Z4877,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2187,Z5486,Z2187,Z2187⟩,⟨Z3012,Z6223,Z3012,Z3012⟩⟩,⟨⟨(R Z588 u44 44),(R Z4126 u86 86),(R Z7258 u104 104),(R Z588 u44 44)⟩,⟨Z1447,(R (R Z5015 u76 76) u100 100),Z1447,Z1447⟩,⟨Z2371,Z5647,Z2371,Z2371⟩,⟨(R u118 Z3208 118),Z6419,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4394 u26 26) u90 90),(R Z7523 u88 88),(R u79 Z743 79)⟩,⟨Z1772,Z5187,Z1772,Z1772⟩,⟨(R u49 Z2551 49),Z5856,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,Z6599,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R Z6985 u104 104),(R u65 Z68 65)⟩,⟨Z1000,(R Z4738 u76 76),(R Z7820 u104 104),Z1000⟩,⟨Z2050,(R (R Z5378 u86 86) u100 100),Z2050,Z2050⟩,⟨(R u127 Z2841 127),Z6130,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,Z7159,(R u79 Z344 79)⟩,⟨(R Z1256 u26 26),Z4901,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2274 108),(R (R Z5519 u26 26) u90 90),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3061 127),Z6280,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4194,Z7356,(R u79 Z660 79)⟩,⟨Z1496,(R Z5054 u76 76),Z1496,Z1496⟩,⟨(R Z2400 u102 102),(R Z5768 u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6468 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4442,(R Z7563 u88 88),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1821,(R Z5212 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2621 113),Z5915,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z6638 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,Z7012,(R u65 Z130 65)⟩,⟨Z1046,(R Z4774 u100 100),Z1046,Z1046⟩,⟨Z2130,(R Z5407 u86 86),Z2130,Z2130⟩,⟨(R u118 Z2896 118),Z6156,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3994 u26 26) u90 90),Z7193,(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),(R (R Z4940 u76 76) u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2327,(R (R Z5560 u26 26) u90 90),Z2327,Z2327⟩,⟨Z3108,Z6338,Z3108,Z3108⟩⟩,⟨⟨Z704,(R Z4290 u86 86),Z7423,Z704⟩,⟨(R (R Z1550 u86 86) u96 96),Z5089,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u108 Z2492 108),(R Z5786 u100 100),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3257 127),Z6530,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4512,(R Z7660 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),Z5245,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,(R Z6047 u88 88),Z2665,Z2665⟩,⟨Z3503,Z6692,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z6925 u104 104),(R u65 Z19 65)⟩,⟨Z935,Z4652,Z7722,Z935⟩,⟨Z2015,(R Z5326 u86 86),Z2015,Z2015⟩,⟨(R Z2698 u100 100),(R Z6076 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R (R Z7088 u88 88) u104 104),(R u65 Z238 65)⟩,⟨Z1130,(R (R Z4823 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u108 Z2166 108),Z5439,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2987 u26 26),Z6202,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4070 u76 76),Z7237,(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1404,Z1404⟩,⟨(R u38 Z2357 38),Z5595,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3162 127),(R Z6380 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4348,(R (R Z7505 u88 88) u104 104),(R u15 Z726 15)⟩,⟨Z1712,(R Z5153 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2534 113),Z5838,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z6568,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z6958 u88 88),(R u1 Z40 1)⟩,⟨Z971,Z4700,Z7767,Z971⟩,⟨Z2038,(R Z5348 u86 86),Z2038,Z2038⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6106,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,Z7129,(R u15 Z308 15)⟩,⟨(R u32 Z1191 32),Z4886,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2214 u44 44),Z5491,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3016 u90 90),(R Z6238 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z618,(R (R Z4134 u26 26) u90 90),Z7279,Z618⟩,⟨(R Z1471 u31 31),(R (R Z5020 u76 76) u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2380,(R Z5671 u100 100),Z2380,Z2380⟩,⟨Z3213,Z6426,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4404 u26 26) u90 90),(R Z7528 u88 88),(R u79 Z747 79)⟩,⟨Z1788,(R Z5195 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2571 113),Z5861,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3399,Z6607,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z6992,Z88⟩,⟨(R u68 Z1010 68),(R Z4746 u76 76),Z7839,(R u68 Z1010 68)⟩,⟨Z2104,(R Z5390 u86 86),Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6136,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z374 u4 4),Z3878,Z7171,(R Z374 u4 4)⟩,⟨Z1274,(R Z4917 u76 76),Z1274,Z1274⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5528 u26 26) u90 90),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3071,(R Z6294 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z678,(R Z4256 u86 86),(R Z7370 u104 104),Z678⟩,⟨(R u32 Z1502 32),Z5072,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5772 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6482,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4460,(R Z7636 u104 104),(R u15 Z765 15)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5220,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2632 113),Z5943,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z6644 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3721,(R Z7019 u104 104),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R (R (R Z4785 u26 26) u86 86) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,(R Z5412 u86 86),Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z6167,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4010 u100 100),(R Z7202 u88 88),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z4946 u76 76) u86 86),Z1371,Z1371⟩,⟨Z2338,(R (R Z5564 u26 26) u90 90),Z2338,Z2338⟩,⟨(R u108 Z3113 108),(R Z6354 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z708,(R Z4298 u86 86),Z7436,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5103 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z5820,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6538,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z864,(R Z4568 u100 100),(R Z7670 u104 104),Z864⟩,⟨(R u38 Z1926 38),(R Z5274 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2669,Z6052,Z2669,Z2669⟩,⟨Z3521,Z6707,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z6936,(R u65 Z23 65)⟩,⟨Z948,Z4664,(R Z7741 u104 104),Z948⟩,⟨(R Z2024 u104 104),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6086,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3787,Z7108,(R u38 Z262 38)⟩,⟨(R Z1154 u31 31),(R Z4860 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2174 108),(R Z5466 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2991 u26 26),(R Z6207 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4092 u76 76),(R Z7241 u104 104),(R u15 Z531 15)⟩,⟨Z1414,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1414,Z1414⟩,⟨Z2361,(R Z5613 u100 100),Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z6398 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4363,(R Z7512 u88 88),(R u15 Z731 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5165,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z5844,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z6576 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z6973,(R u1 Z44 1)⟩,⟨Z977,Z4712,(R Z7781 u104 104),Z977⟩,⟨(R u38 Z2042 38),(R Z5355 u86 86),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6112,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7134,(R u15 Z320 15)⟩,⟨(R u32 Z1197 32),Z4890,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2223 108),Z5508,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),Z6254,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4160,(R (R Z7313 u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1481,(R Z5032 u76 76),Z1481,Z1481⟩,⟨Z2387,Z5706,Z2387,Z2387⟩,⟨(R u118 Z3218 118),Z6450,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4412 u26 26) u90 90),(R (R Z7539 u88 88) u104 104),(R u79 Z751 79)⟩,⟨Z1809,(R Z5201 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2575 113),Z5870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,Z6619,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z6997,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1018 u88 88),(R (R Z4754 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2109,(R Z5396 u86 86),Z2109,Z2109⟩,⟨Z2878,(R Z6142 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z390 68),Z3882,Z7177,(R u68 Z390 68)⟩,⟨(R Z1283 u90 90),(R Z4924 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z6310,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z690,(R Z4264 u86 86),(R Z7399 u88 88),Z690⟩,⟨(R u32 Z1514 32),(R (R Z5078 u86 86) u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5777 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6495,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4476 u100 100),(R Z7645 u104 104),(R u79 Z786 79)⟩,⟨(R u38 Z1879 38),(R (R Z5228 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2636 113),Z6032,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,Z6658,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3737,(R Z7039 u88 88),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1077,(R Z4792 u86 86),Z1077,Z1077⟩,⟨Z2143,(R Z5417 u86 86),Z2143,Z2143⟩,⟨(R u113 Z2943 113),Z6174,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z4022,(R Z7206 u88 88),Z472⟩,⟨Z1383,(R (R Z4950 u76 76) u86 86),Z1383,Z1383⟩,⟨Z2344,(R (R Z5569 u26 26) u90 90),Z2344,Z2344⟩,⟨Z3119,(R Z6363 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z712,(R Z4306 u86 86),(R Z7446 u104 104),Z712⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5109 u26 26) u90 90),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2515 49),Z5824,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z6544 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4576 u100 100),Z7689,(R Z888 u26 26)⟩,⟨(R u38 Z1933 38),Z5307,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2673,Z6059,Z2673,Z2673⟩,⟨Z3536,(R Z6894 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R Z6947 u88 88),(R u65 Z27 65)⟩,⟨Z952,Z4676,(R Z7748 u104 104),Z952⟩,⟨Z2029,(R (R (R Z5336 u26 26) u86 86) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2738 113),Z6091,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z275,Z3800,Z7118,Z275⟩,⟨(R Z1176 u88 88),(R Z4864 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2178 108),(R Z5472 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,Z6212,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),(R Z4104 u76 76),(R Z7250 u104 104),(R u79 Z556 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z4988 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2365 38),Z5629,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3198 u54 54),Z6410,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R Z7518 u88 88),(R u15 Z737 15)⟩,⟨(R Z1763 u102 102),Z5175,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z5851,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6588,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3665,Z6979,(R u68 (R u65 Z64 65) 68)⟩,⟨Z985,(R Z4733 u76 76),(R Z7800 u104 104),Z985⟩,⟨(R u38 Z2046 38),(R (R Z5374 u86 86) u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2826 63),Z6120,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R Z7145 u104 104),(R u79 Z335 79)⟩,⟨Z1205,Z4894,Z1205,Z1205⟩,⟨Z2235,(R (R Z5514 u26 26) u90 90),Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6264,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4180,(R Z7336 u104 104),(R u79 Z656 79)⟩,⟨Z1491,(R Z5042 u76 76),Z1491,Z1491⟩,⟨(R Z2396 u102 102),(R Z5764 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3222,Z6458,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4420 u26 26) u90 90),(R (R Z7548 u88 88) u104 104),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R Z5206 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z5895,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3436,Z6628,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,Z7006,(R u65 Z126 65)⟩,⟨Z1032,Z4766,Z1032,Z1032⟩,⟨Z2115,(R Z5401 u86 86),Z2115,Z2115⟩,⟨(R Z2883 u54 54),Z6147,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,(R Z7188 u88 88),(R u1 Z415 1)⟩,⟨Z1341,(R Z4935 u76 76),Z1341,Z1341⟩,⟨Z2317,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2317,Z2317⟩,⟨Z3101,(R Z6323 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z696,(R (R Z4276 u86 86) u100 100),(R Z7403 u88 88),Z696⟩,⟨Z1536,(R Z5084 u86 86),Z1536,Z1536⟩,⟨(R Z2476 u44 44),(R Z5781 u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),Z6510,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4496,Z7651,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R (R Z5233 u26 26) u90 90),Z1912,Z1912⟩,⟨Z2655,Z6040,Z2655,Z2655⟩,⟨Z3496,Z6670,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3756,Z7049,(R u1 Z213 1)⟩,⟨Z1082,(R (R Z4799 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2153,(R (R Z5423 u26 26) u90 90),Z2153,Z2153⟩,⟨(R u113 Z2953 113),Z6186,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4036,(R Z7214 u88 88),(R Z485 u26 26)⟩,⟨Z1392,(R (R Z4956 u76 76) u100 100),Z1392,Z1392⟩,⟨Z2349,(R (R Z5579 u26 26) u90 90),Z2349,Z2349⟩,⟨(R u63 Z3127 63),(R Z6370 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z716,(R (R Z4316 u26 26) u90 90),(R Z7471 u104 104),Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z5828,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6554,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4584 u100 100),Z7696,(R Z913 u86 86)⟩,⟨(R u38 Z1942 38),(R Z5315 u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2684,Z6064,Z2684,Z2684⟩,⟨Z3553,Z6906,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z6914,(R u1 Z9 1)⟩,⟨Z925,Z4640,(R Z7714 u104 104),Z925⟩,⟨Z1983,(R Z5323 u86 86),Z1983,Z1983⟩,⟨Z2695,Z6071,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7083 u88 88),(R u65 Z232 65)⟩,⟨Z1093,(R (R (R Z4816 u26 26) u90 90) u100 100),Z1093,Z1093⟩,⟨(R u108 Z2163 108),(R (R Z5429 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2965,Z6198,Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4058 u76 76) u86 86),Z7229,(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),(R Z4963 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2354,(R (R Z5584 u26 26) u90 90),Z2354,Z2354⟩,⟨(R u127 Z3152 127),(R (R Z6376 u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,Z4338,(R Z7502 u88 88),Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5150 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z5834,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6560,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z6952 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z967,Z4694,Z7756,Z967⟩,⟨Z2035,(R Z5344 u86 86),Z2035,Z2035⟩,⟨(R u118 Z2781 118),Z6102,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3830,Z7125,(R (R Z297 u86 86) u102 102)⟩,⟨Z1185,Z4879,Z1185,Z1185⟩,⟨Z2189,Z5487,Z2189,Z2189⟩,⟨(R Z3013 u90 90),Z6230,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4128 u86 86),Z7262,(R (R Z589 u4 4) u44 44)⟩,⟨Z1452,(R (R Z5016 u76 76) u100 100),Z1452,Z1452⟩,⟨Z2375,Z5650,Z2375,Z2375⟩,⟨Z3209,Z6420,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4396 u26 26) u90 90),(R (R Z7524 u88 88) u104 104),(R u79 Z744 79)⟩,⟨Z1773,Z5191,Z1773,Z1773⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5857,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3394,Z6600,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z6986,(R u65 Z69 65)⟩,⟨(R u68 Z1004 68),(R (R Z4741 u76 76) u100 100),(R Z7822 u104 104),(R u68 Z1004 68)⟩,⟨Z2055,(R (R Z5379 u86 86) u100 100),Z2055,Z2055⟩,⟨(R u127 Z2846 127),Z6131,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,Z7162,(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R (R Z4905 u76 76) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2280 108),(R (R Z5520 u26 26) u90 90),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3062 127),Z6282,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R (R Z4198 u26 26) u90 90),Z7359,Z671⟩,⟨Z1497,(R Z5057 u86 86),Z1497,Z1497⟩,⟨Z2401,(R Z5769 u100 100),Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z6470,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4444,(R Z7590 u104 104),(R u15 Z762 15)⟩,⟨Z1824,Z5215,Z1824,Z1824⟩,⟨(R u113 Z2622 113),Z5923,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,(R Z6639 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3716,Z7015,(R u68 Z173 68)⟩,⟨Z1063,Z4776,Z1063,Z1063⟩,⟨Z2131,(R Z5408 u86 86),Z2131,Z2131⟩,⟨(R (R Z2910 u88 88) u104 104),Z6158,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3996 u26 26) u90 90),Z7194,(R u65 Z441 65)⟩,⟨(R Z1366 u31 31),(R (R (R Z4942 u76 76) u86 86) u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2329,(R (R Z5561 u26 26) u90 90),Z2329,Z2329⟩,⟨(R u108 Z3109 108),Z6346,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z705,(R Z4292 u86 86),(R Z7427 u104 104),Z705⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5092 u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u108 Z2493 108),Z5817,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3258 127),Z6534,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4558 u100 100),Z7663,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5248 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2666,(R Z6048 u88 88),Z2666,Z2666⟩,⟨Z3506,Z6698,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z6932 u88 88),(R u65 Z20 65)⟩,⟨Z939,Z4656,Z7733,Z939⟩,⟨Z2016,(R (R (R Z5327 u26 26) u86 86) u90 90),Z2016,Z2016⟩,⟨(R Z2699 u100 100),Z6078,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R Z7089 u88 88),(R u65 Z239 65)⟩,⟨Z1133,(R (R Z4824 u26 26) u90 90),Z1133,Z1133⟩,⟨Z2168,Z5440,Z2168,Z2168⟩,⟨(R Z2988 u26 26),Z6203,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z512,(R Z4072 u76 76),Z7238,Z512⟩,⟨(R u32 Z1411 32),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2358,(R Z5609 u100 100),Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6386 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4356,(R Z7508 u88 88),(R u15 Z727 15)⟩,⟨(R u38 Z1723 38),(R Z5154 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2535 113),Z5839,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),Z6571,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z6964 u104 104),(R u1 Z41 1)⟩,⟨Z972,Z4704,(R Z7769 u104 104),Z972⟩,⟨Z2039,(R Z5350 u86 86),Z2039,Z2039⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6107,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R Z7130 u104 104),(R u15 Z309 15)⟩,⟨Z1192,Z4887,Z1192,Z1192⟩,⟨(R u108 Z2217 108),Z5503,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3017 u90 90),Z6242,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4136 u26 26) u90 90),(R Z7308 u88 88),(R u15 Z621 15)⟩,⟨Z1478,(R Z5029 u76 76),Z1478,Z1478⟩,⟨Z2381,Z5688,Z2381,Z2381⟩,⟨(R u118 Z3214 118),Z6434,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4406 u26 26) u90 90),(R Z7530 u88 88),(R u79 Z748 79)⟩,⟨Z1789,(R Z5196 u86 86),Z1789,Z1789⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5863,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3412,Z6608,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,Z6993,(R u1 Z100 1)⟩,⟨Z1011,(R Z4747 u76 76),Z7841,Z1011⟩,⟨Z2105,(R Z5391 u86 86),Z2105,Z2105⟩,⟨(R u127 Z2852 127),Z6138,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z3879,Z7173,Z377⟩,⟨Z1277,(R (R Z4921 u76 76) u86 86),Z1277,Z1277⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5530 u26 26) u90 90),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3086,Z6298,Z3086,Z3086⟩⟩,⟨⟨Z683,(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z7379 u104 104),Z683⟩,⟨(R u32 Z1503 32),(R Z5073 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5773 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6490,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4462,Z7642,(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5221,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2633 113),Z5951,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,(R Z6650 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3724,(R Z7021 u104 104),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1072 u86 86),(R Z4786 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2136,(R Z5413 u86 86),Z2136,Z2136⟩,⟨(R u49 Z2930 49),Z6168,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4012 u100 100),(R Z7203 u88 88),(R u65 Z450 65)⟩,⟨Z1377,(R (R Z4947 u76 76) u86 86),Z1377,Z1377⟩,⟨Z2341,(R (R Z5566 u26 26) u90 90),Z2341,Z2341⟩,⟨(R u108 Z3114 108),(R Z6358 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z709,(R Z4300 u86 86),(R Z7437 u104 104),Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),Z5821,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),Z6539,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4570 u100 100),(R Z7672 u104 104),(R Z885 u26 26)⟩,⟨(R u38 Z1928 38),Z5288,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2670,Z6054,Z2670,Z2670⟩,⟨Z3525,(R Z6887 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z6937,(R u65 Z24 65)⟩,⟨Z949,Z4666,Z7742,Z949⟩,⟨(R Z2025 u104 104),(R (R (R Z5333 u26 26) u86 86) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6087,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u38 Z263 38),Z3793,Z7110,(R u38 Z263 38)⟩,⟨Z1167,(R Z4861 u100 100),Z1167,Z1167⟩,⟨(R u108 Z2175 108),(R Z5469 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,(R Z6208 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R Z4094 u76 76),Z7245,(R u79 Z550 79)⟩,⟨Z1429,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1429,Z1429⟩,⟨(R u38 Z2362 38),(R Z5614 u100 100),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,(R Z6400 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),Z4368,(R Z7513 u88 88),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5166,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z5845,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6579,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,Z6974,(R u1 Z45 1)⟩,⟨Z979,Z4718,Z7795,Z979⟩,⟨(R u38 Z2043 38),(R Z5356 u86 86),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2806,(R Z6114 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3858,Z7136,(R u79 Z328 79)⟩,⟨(R u32 Z1199 32),Z4891,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2224 108),(R (R Z5509 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),Z6255,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4164,(R Z7317 u88 88),(R u79 Z646 79)⟩,⟨Z1482,(R Z5033 u76 76),Z1482,Z1482⟩,⟨Z2390,(R Z5761 u100 100),Z2390,Z2390⟩,⟨Z3219,Z6454,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4414 u26 26) u90 90),(R Z7542 u88 88),(R u79 Z753 79)⟩,⟨Z1810,(R Z5202 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2576 113),Z5879,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3432,Z6620,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,Z6998,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z4758 u100 100),Z1023,Z1023⟩,⟨Z2110,(R Z5397 u86 86),Z2110,Z2110⟩,⟨(R Z2880 u54 54),(R Z6143 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3883,Z7178,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R (R Z4927 u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z6311,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z691,(R Z4266 u86 86),(R Z7400 u88 88),Z691⟩,⟨(R u32 Z1515 32),(R Z5080 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5778 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6498,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4482,Z7646,(R u79 Z788 79)⟩,⟨Z1891,(R (R Z5229 u26 26) u90 90),Z1891,Z1891⟩,⟨Z2645,Z6034,Z2645,Z2645⟩,⟨Z3491,Z6659,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3739,Z7042,Z194⟩,⟨Z1078,(R Z4795 u86 86),Z1078,Z1078⟩,⟨Z2144,(R (R Z5418 u26 26) u90 90),Z2144,Z2144⟩,⟨(R u113 Z2946 113),(R Z6178 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u26 26),Z4024,(R Z7207 u88 88),(R Z482 u26 26)⟩,⟨Z1387,(R (R Z4951 u76 76) u86 86),Z1387,Z1387⟩,⟨Z2345,(R (R Z5570 u26 26) u90 90),Z2345,Z2345⟩,⟨Z3124,(R Z6364 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z713,(R Z4310 u86 86),Z7450,Z713⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5111 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2518 49),Z5825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z6546,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4578 u100 100),(R Z7690 u104 104),(R Z889 u26 26)⟩,⟨(R u38 Z1935 38),Z5310,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2678,Z6060,Z2678,Z2678⟩,⟨Z3538,Z6902,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R Z6948 u88 88),(R u65 Z28 65)⟩,⟨Z960,Z4678,(R Z7750 u104 104),Z960⟩,⟨(R u38 Z2031 38),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2739 113),Z6092,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3823,Z7119,Z284⟩,⟨(R Z1177 u88 88),(R Z4865 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z5481,Z2180,Z2180⟩,⟨Z3003,Z6218,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),(R Z4112 u76 76),Z7251,(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4989 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),Z5630,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3200,Z6411,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7519 u88 88),(R u15 Z739 15)⟩,⟨Z1765,Z5178,Z1765,Z1765⟩,⟨(R u49 Z2545 49),Z5853,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z6590,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3666,Z6982,(R u68 (R u65 Z65 65) 68)⟩,⟨Z988,(R (R Z4735 u76 76) u86 86),(R Z7802 u104 104),Z988⟩,⟨Z2047,(R (R Z5375 u86 86) u100 100),Z2047,Z2047⟩,⟨(R u127 Z2834 127),Z6122,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R Z7154 u104 104),(R u79 Z340 79)⟩,⟨Z1235,Z4895,Z1235,Z1235⟩,⟨Z2241,(R (R Z5516 u26 26) u90 90),Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R Z6267 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4184,Z7340,(R u79 Z657 79)⟩,⟨Z1493,(R Z5044 u76 76),Z1493,Z1493⟩,⟨Z2397,(R Z5765 u100 100),Z2397,Z2397⟩,⟨(R u118 Z3223 118),Z6459,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z758,Z4424,(R (R Z7549 u88 88) u104 104),Z758⟩,⟨(R Z1815 u100 100),(R Z5207 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z5903,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z6630 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,Z7008,(R u65 Z127 65)⟩,⟨Z1037,(R Z4768 u86 86),Z1037,Z1037⟩,⟨Z2119,(R Z5403 u86 86),Z2119,Z2119⟩,⟨Z2884,Z6148,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z426 1),Z3984,Z7190,(R u1 Z426 1)⟩,⟨Z1343,(R (R Z4937 u76 76) u86 86),Z1343,Z1343⟩,⟨Z2318,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2318,Z2318⟩,⟨(R u108 Z3105 108),Z6326,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z697,(R Z4282 u86 86),(R (R Z7404 u88 88) u104 104),Z697⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5085 u86 86),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R Z2477 u44 44),(R Z5783 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z6518,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4498,(R Z7653 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R Z5237 u100 100),Z1913,Z1913⟩,⟨Z2656,Z6042,Z2656,Z2656⟩,⟨Z3498,Z6671,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3758,Z7058,(R u65 Z221 65)⟩,⟨Z1084,(R Z4803 u100 100),Z1084,Z1084⟩,⟨Z2154,(R (R Z5424 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z6190,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,Z4038,Z7215,Z492⟩,⟨Z1393,(R Z4958 u76 76),Z1393,Z1393⟩,⟨(R u38 Z2350 38),(R (R Z5580 u26 26) u90 90),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3128 63),(R Z6371 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z717,Z4320,(R Z7490 u88 88),Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5128 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z5829,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6555,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z914 u90 90),Z4624,(R Z7698 u104 104),(R Z914 u90 90)⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R Z5317 u86 86) u100 100),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2686,Z6066,Z2686,Z2686⟩,⟨Z3555,Z6907,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z6918 u88 88),(R u1 Z12 1)⟩,⟨Z926,Z4644,(R Z7715 u104 104),Z926⟩,⟨Z2001,(R Z5324 u86 86),Z2001,Z2001⟩,⟨(R Z2696 u100 100),Z6072,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7084 u88 88),(R u65 Z233 65)⟩,⟨(R Z1100 u54 54),(R (R Z4819 u26 26) u90 90),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u108 Z2164 108),(R (R Z5430 u26 26) u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2966,Z6199,Z2966,Z2966⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4060 u76 76) u86 86),(R Z7231 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1402,(R Z4964 u76 76),Z1402,Z1402⟩,⟨Z2355,(R (R Z5586 u26 26) u90 90),Z2355,Z2355⟩,⟨(R u127 Z3153 127),(R Z6378 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z722,Z4340,(R Z7503 u88 88),Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5151 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z5835,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6566,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R Z6955 u88 88),(R u65 Z34 65)⟩,⟨Z969,Z4696,Z7758,Z969⟩,⟨Z2036,(R Z5345 u86 86),Z2036,Z2036⟩,⟨(R u118 Z2790 118),Z6103,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3831,Z7127,(R (R Z298 u86 86) u102 102)⟩,⟨(R u32 Z1187 32),Z4880,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2211 u44 44),Z5489,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3014 u90 90),Z6231,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4130,(R Z7265 u104 104),(R (R Z590 u4 4) u44 44)⟩,⟨Z1454,(R (R Z5017 u76 76) u100 100),Z1454,Z1454⟩,⟨Z2377,(R Z5665 u100 100),Z2377,Z2377⟩,⟨(R u118 Z3211 118),(R Z6422 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4400 u26 26) u90 90),(R Z7525 u88 88),(R u79 Z745 79)⟩,⟨Z1774,(R Z5193 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2569 113),Z5859,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z6603 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,Z6989,(R u65 Z70 65)⟩,⟨Z1005,(R Z4744 u76 76),(R Z7827 u104 104),Z1005⟩,⟨Z2083,(R (R Z5380 u86 86) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6132,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3875,Z7167,Z353⟩,⟨(R Z1260 u26 26),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3063 127),Z6290,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,Z4242,Z7361,Z676⟩,⟨Z1499,(R (R Z5059 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5770 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6472,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4452,Z7633,(R u15 Z763 15)⟩,⟨Z1830,Z5218,Z1830,Z1830⟩,⟨(R u113 Z2623 113),Z5931,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z6640 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3718,(R Z7016 u104 104),(R u68 Z179 68)⟩,⟨Z1064,Z4781,Z1064,Z1064⟩,⟨Z2133,(R Z5410 u86 86),Z2133,Z2133⟩,⟨Z2912,Z6159,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4000,(R Z7195 u104 104),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z4944 u76 76) u86 86),Z1369,Z1369⟩,⟨Z2330,(R (R Z5562 u26 26) u90 90),Z2330,Z2330⟩,⟨Z3110,(R Z6350 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z706,(R Z4294 u86 86),Z7434,Z706⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5094,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u108 Z2499 108),Z5818,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3259 127),Z6535,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4560 u100 100),(R Z7667 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5269 u100 100),Z1923,Z1923⟩,⟨Z2667,Z6050,Z2667,Z2667⟩,⟨Z3517,Z6699,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z6934,(R u65 Z21 65)⟩,⟨Z940,Z4658,(R Z7734 u104 104),Z940⟩,⟨Z2019,(R (R (R Z5328 u26 26) u86 86) u90 90),Z2019,Z2019⟩,⟨Z2700,Z6079,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3773,(R Z7091 u88 88),Z247⟩,⟨Z1142,(R Z4828 u100 100),Z1142,Z1142⟩,⟨Z2169,Z5441,Z2169,Z2169⟩,⟨(R Z2989 u26 26),Z6204,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4082 u76 76) u100 100),Z7239,(R u15 Z518 15)⟩,⟨(R u32 Z1412 32),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2359 38),(R Z5610 u100 100),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),(R Z6387 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4360,(R Z7509 u88 88),(R u15 Z728 15)⟩,⟨(R u38 Z1725 38),(R Z5155 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2536 113),Z5840,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z6572,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z6971,(R u1 Z42 1)⟩,⟨Z974,Z4708,Z7770,Z974⟩,⟨Z2040,(R Z5351 u86 86),Z2040,Z2040⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6108,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,Z7131,(R u15 Z314 15)⟩,⟨(R u32 Z1193 32),Z4888,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2218 108),Z5505,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,Z6246,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),Z4140,(R Z7309 u88 88),(R u15 Z622 15)⟩,⟨Z1479,(R Z5030 u76 76),Z1479,Z1479⟩,⟨Z2384,Z5689,Z2384,Z2384⟩,⟨Z3215,Z6438,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4408 u26 26) u90 90),(R (R Z7532 u88 88) u104 104),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5198 u86 86) u100 100),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5866,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3417,Z6615,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R Z6994 u104 104),(R u1 Z102 1)⟩,⟨(R u68 Z1012 68),(R Z4748 u76 76),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2107,(R Z5393 u86 86),Z2107,Z2107⟩,⟨Z2855,Z6139,Z2855,Z2855⟩⟩,⟨⟨(R Z378 u4 4),Z3880,(R Z7174 u88 88),(R Z378 u4 4)⟩,⟨Z1280,(R Z4922 u76 76),Z1280,Z1280⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5531 u26 26) u90 90),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3092 u44 44),Z6302,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z688,(R (R (R Z4260 u26 26) u86 86) u90 90),(R Z7380 u104 104),Z688⟩,⟨(R u32 Z1504 32),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5774 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z6492,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4464,Z7643,(R u15 Z767 15)⟩,⟨Z1871,(R (R Z5222 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6030,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z6651 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3733,Z7023,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R (R Z4789 u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2141,(R Z5414 u86 86),Z2141,Z2141⟩,⟨(R u49 Z2932 49),Z6170,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4018,(R Z7204 u88 88),(R u65 Z452 65)⟩,⟨Z1381,(R (R Z4948 u76 76) u86 86),Z1381,Z1381⟩,⟨Z2342,(R (R Z5567 u26 26) u90 90),Z2342,Z2342⟩,⟨(R u108 Z3116 108),(R Z6360 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z710,(R Z4302 u86 86),Z7441,Z710⟩,⟨(R u32 Z1617 32),(R (R Z5107 u26 26) u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2511 49),Z5822,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6540,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z886 u26 26),(R Z4572 u100 100),Z7677,(R Z886 u26 26)⟩,⟨(R u38 Z1929 38),Z5289,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2671,Z6056,Z2671,Z2671⟩,⟨Z3527,Z6890,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z6939 u104 104),(R u65 Z25 65)⟩,⟨Z950,Z4668,Z7744,Z950⟩,⟨(R Z2027 u104 104),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6088,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u38 Z267 38),Z3794,Z7112,(R u38 Z267 38)⟩,⟨Z1168,(R Z4862 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2176 108),(R Z5470 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2994,Z6210,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R Z4098 u76 76),Z7248,(R u79 Z551 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z4981 u76 76) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2363 38),(R Z5615 u100 100),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3187,Z6402,Z3187,Z3187⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4372 u26 26) u90 90),(R Z7514 u88 88),(R u15 Z734 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5167,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2541,Z5847,Z2541,Z2541⟩,⟨Z3320,Z6580,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3656,(R Z6975 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z981,Z4724,(R Z7797 u104 104),Z981⟩,⟨(R u38 Z2044 38),(R Z5357 u86 86),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2814 63),(R Z6116 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R Z7138 u104 104),(R u79 Z331 79)⟩,⟨(R u32 Z1200 32),Z4892,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2225 108),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3045 127),Z6256,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,Z7332,(R u79 Z647 79)⟩,⟨Z1483,(R Z5037 u76 76),Z1483,Z1483⟩,⟨Z2393,(R Z5762 u100 100),Z2393,Z2393⟩,⟨(R u118 Z3220 118),Z6455,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4416 u26 26) u90 90),(R Z7543 u88 88),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R Z5204 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2577 113),Z5883,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3433,Z6626,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3697,Z7000,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1025,Z4761,Z1025,Z1025⟩,⟨Z2112,(R Z5398 u86 86),Z2112,Z2112⟩,⟨(R Z2881 u54 54),(R Z6144 u104 104),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z406,Z3885,(R Z7181 u104 104),Z406⟩,⟨(R Z1286 u90 90),(R Z4929 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2312,Z2312⟩,⟨Z3099,Z6319,Z3099,Z3099⟩⟩,⟨⟨Z694,(R (R Z4273 u86 86) u100 100),(R Z7401 u88 88),Z694⟩,⟨(R u32 Z1516 32),(R Z5082 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2454,(R Z5779 u100 100),Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z6503,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4484,Z7648,(R u79 Z793 79)⟩,⟨Z1897,(R (R Z5231 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2647,Z6035,Z2647,Z2647⟩,⟨Z3493,Z6662,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3741,Z7043,(R u1 Z200 1)⟩,⟨Z1079,(R Z4796 u86 86),Z1079,Z1079⟩,⟨Z2145,(R (R Z5419 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u113 Z2947 113),Z6182,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4026,(R (R Z7208 u88 88) u104 104),(R Z483 u26 26)⟩,⟨Z1389,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1389,Z1389⟩,⟨Z2347,(R (R Z5573 u26 26) u90 90),Z2347,Z2347⟩,⟨(R u63 Z3125 63),(R Z6366 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z714,(R Z4312 u86 86),(R Z7454 u104 104),Z714⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5113 u26 26) u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2524 49),Z5826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6547,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4580 u100 100),Z7693,(R (R Z911 u86 86) u90 90)⟩,⟨(R u38 Z1937 38),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2680,Z6062,Z2680,Z2680⟩,⟨Z3542,(R Z6903 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R Z6949 u88 88),(R u65 Z29 65)⟩,⟨Z964,Z4680,(R Z7751 u104 104),Z964⟩,⟨(R u38 Z2032 38),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2743 113),Z6098,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,Z7120,(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R Z4866 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2181,Z5483,Z2181,Z2181⟩,⟨Z3005,Z6219,Z3005,Z3005⟩⟩,⟨⟨(R Z562 u76 76),(R Z4114 u76 76),Z7253,(R Z562 u76 76)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5013 u76 76) u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2367,Z5634,Z2367,Z2367⟩,⟨(R Z3201 u54 54),Z6412,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4390 u26 26) u90 90),(R Z7521 u88 88),(R (R u15 Z741 15) u31 31)⟩,⟨Z1770,Z5180,Z1770,Z1770⟩,⟨(R u49 Z2549 49),Z5854,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z6591,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z6983,(R u65 Z66 65)⟩,⟨Z998,(R Z4736 u76 76),Z7804,Z998⟩,⟨Z2048,(R (R Z5376 u86 86) u100 100),Z2048,Z2048⟩,⟨(R u127 Z2837 127),Z6126,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R Z7155 u104 104),(R u79 Z341 79)⟩,⟨Z1247,Z4896,Z1247,Z1247⟩,⟨(R u108 Z2269 108),(R (R Z5517 u26 26) u90 90),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3056 127),Z6270,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4190 u86 86),(R Z7346 u104 104),(R u79 Z658 79)⟩,⟨Z1494,(R Z5051 u76 76),Z1494,Z1494⟩,⟨(R Z2398 u102 102),(R Z5766 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3226,(R Z6466 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z759 15),(R Z4432 u100 100),(R (R Z7551 u88 88) u104 104),(R u15 Z759 15)⟩,⟨Z1817,(R (R Z5208 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z5907,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R Z6631 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R Z7009 u104 104),(R u65 Z128 65)⟩,⟨Z1038,Z4769,Z1038,Z1038⟩,⟨Z2121,(R Z5404 u86 86),Z2121,Z2121⟩,⟨(R Z2885 u54 54),Z6154,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u86 86),Z7191,(R u65 Z434 65)⟩,⟨Z1355,(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),Z1355,Z1355⟩,⟨Z2319,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2319,Z2319⟩,⟨Z3106,Z6334,Z3106,Z3106⟩⟩,⟨⟨Z702,(R Z4284 u86 86),(R Z7408 u88 88),Z702⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5086 u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2478,(R Z5784 u100 100),Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z6519,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4500,Z7654,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),Z5239,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2657,Z6043,Z2657,Z2657⟩,⟨Z3500,Z6690,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3759,Z7062,(R u65 Z225 65)⟩,⟨Z1087,Z4810,Z1087,Z1087⟩,⟨Z2155,(R (R Z5425 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u113 Z2956 113),Z6194,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,Z4040,Z7216,Z503⟩,⟨Z1394,(R Z4959 u76 76),Z1394,Z1394⟩,⟨Z2351,(R (R Z5581 u26 26) u90 90),Z2351,Z2351⟩,⟨(R u63 Z3138 63),(R Z6372 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z718,Z4322,(R Z7491 u88 88),Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z5830,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6556,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4628,Z7702,(R (R Z915 u86 86) u90 90)⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z5319 u86 86),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2688,Z6067,Z2688,Z2688⟩,⟨Z3557,Z6908,Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34957 ok34957)
