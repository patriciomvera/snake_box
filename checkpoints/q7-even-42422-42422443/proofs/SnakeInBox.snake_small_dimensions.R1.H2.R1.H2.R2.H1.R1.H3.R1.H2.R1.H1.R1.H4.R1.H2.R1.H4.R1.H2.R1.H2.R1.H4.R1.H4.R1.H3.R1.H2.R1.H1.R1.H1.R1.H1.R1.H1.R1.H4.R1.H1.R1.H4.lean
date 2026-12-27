import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 1098986069003403332) (lf 57349)) (node (lf 7046766629) (lf 900805692213428252) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285802479684) (lf 1117002666804641864) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 68727597867123) (lf 6789203541226405904404) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624254603) (lf 7895963147455695224848) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 981877083783823400) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 12348809272) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 846774590507466788) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840614172431630340) (lf 85765396856856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393267) (lf 9150539918246993887276) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 1098953083654012936) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 7231970451485188653106) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 1008916274136809496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 8265042165009354391606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 9395535884) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 9002956965054864048184) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 134153975529546) (lf 4630585349)) (node (lf 1532043) (lf 8265096193911231774748) (lf 1532043) (lf 1532043)) (node (lf 62128917192777) (lf 1008923971792142422) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905641205973) (lf 8117396136133673811988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95118293082253) (lf 9150359758868735950864) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 9298122875837170237480) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 945864779774967878) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852565098911132447113276) (lf 101162049536036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 954855485616750616) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 963870381587218484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 846751503716155400) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 9002920932959310135346) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 1135043453861691416) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 8265042167208377647162) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 8117396131735627300876) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 9002893916859104002108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 1008923977362178134) (lf 9003002015344788996178) (lf 10134560903)) (node (lf 12684992653) (lf 774711499179786280) (lf 12684992653) (lf 12684992653)) (node (lf 102158438020456222074355730) (lf 9127321608) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 8707745989688981749780) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 7379535378184181071888) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772813353) (lf 981879282806980652) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 1062957271447273508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 1116987273641295896) (lf 3959660571) (lf 3959660571)) (node (lf 139100905906333) (lf 7516717108) (lf 139100905906333) (lf 139100905906333)) (node (lf 876647) (lf 114358336749576) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 9003074055346641010738) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 6862963500321660567580) (lf 2214830097) (lf 2214830097)) (node (lf 114362699792580) (lf 109958679560256) (lf 114362699792580) (lf 114362699792580)) (node (lf 110016824881924623630630956) (lf 8707745985290935238668) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277139) (lf 12617318460) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79791760605869320014209028) (lf 6198808649475800924176) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1369155862324903952) (lf 92366493351976) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 51132995625029) (lf 882786897200971796) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125199416) (lf 9002947938064399990804) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 7896161305839299887120) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 9297996777246626889772) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869853) (lf 81372987424776) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 15838576676) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 100063074762776) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 1008926169741606964) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7231790286609372577804) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 9002893914660080746552) (lf 3162419) (lf 3162419))) (node (node (lf 88253503491431971867082756) (lf 1008892084880834588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6241738821) (lf 1135043453861691456) (lf 6241738821) (lf 6241738821)) (node (lf 7584161873) (lf 134149814779916) (lf 7584161873) (lf 7584161873)) (node (lf 3408225) (lf 7748569367438147846212) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 115462009143366) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 1008892084880932892) (lf 3825541129) (lf 3825541129)) (node (lf 13960298694) (lf 963886876006727764) (lf 13960298694) (lf 13960298694)) (node (lf 68727329169461) (lf 7453286327881157722132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 9150341744470226436112) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 1134999473396121640) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 945859282216828988) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 936846584397053988) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 954848888546885656) (lf 85771907383428) (lf 85771907383428)) (node (lf 16845856947) (lf 963864885774172204) (lf 16845856947) (lf 16845856947)) (node (lf 123709890928797) (lf 6936804508817045258248) (lf 123709890928797) (lf 123709890928797)) (node (lf 3187075) (lf 8117414167024857743410) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 1008922871206674456) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027664485213765386246) (lf 954863184077553718) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500755017) (lf 1098955282677268492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 134152767569976) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 120960238452816) (lf 4630683653)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078722576) (lf 1008926170815397978) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135043461982863572) (lf 7231970434992514236436) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 774698310208405636) (lf 79169132593168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 1008898683024703528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254360342726) (lf 13556768842) (lf 135254360342726) (lf 135254360342726)) (node (lf 139105067245757) (lf 891816085010481188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 963870385950048390) (lf 1116985074618007576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221912093) (lf 102258876825652) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095471648) (lf 7674728314962298044424) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 9002947954557074407474) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 6862945485923151052828) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941739) (lf 7231970430594467725324) (lf 1941739) (lf 1941739)) (node (lf 3457353) (lf 891816087292264508) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 79168327057424) (lf 134155183489116) (lf 13355901063)) (node (lf 129754989961356) (lf 8043555127638289121320) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605361361107) (lf 1062924286098661384) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817673) (lf 954842291477413904) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558553) (lf 1135001672419278892) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820241050) (lf 7305541231908302716936) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345000124) (lf 13556596772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 4295393304) (lf 10537361547) (lf 10537361547)) (node (lf 1135011022429847708) (lf 1008916274136809524) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892581) (lf 115457848393736) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 8117414170323392626744) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 7895981168451274506268) (lf 4362346521) (lf 4362346521)) (node (lf 114362699776136) (lf 116555749425216) (lf 114362699776136) (lf 114362699776136)) (node (lf 1135037413930598572) (lf 111060070252556) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424597) (lf 8707854098070271393852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92918464454789) (lf 7379400270195359711248) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031319405306755432466) (lf 819747498674798632) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 9932890132) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 9002956945263654748180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 8043744265628499492880) (lf 12013756563) (lf 12013756563)) (node (lf 12416630952) (lf 981879282807078956) (lf 12416630952) (lf 12416630952)) (node (lf 53332555767837) (lf 9002677715489687502856) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 1098999263142838308) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 102262098051096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 1117015860944044084) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7748299120674179547148) (lf 7315693605) (lf 7315693605)) (node (lf 3408183) (lf 8707755016679445807160) (lf 3408183) (lf 3408183))) (node (node (lf 88255274414894044026257412) (lf 6863008536317934354460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241738765) (lf 9150539933640156676168) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 1062926485121990668) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 8707800059272789360708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 134153707094086) (lf 1138823)) (node (lf 12416524425) (lf 7822320292945868685340) (lf 12416524425) (lf 12416524425)) (node (lf 1654982) (lf 9150593983432754987092) (lf 1654982) (lf 1654982)) (node (lf 112434528969722038816768052) (lf 801722104512135188) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3020038157) (lf 6862963493724590800912) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286613) (lf 9298059825442386935848) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364884) (lf 891820484734795844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732084797) (lf 1062947375842476068) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 954848892909928580) (lf 85769423388696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026805) (lf 1008900882047959084) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008927827197329564) (lf 8117396129536604045320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293443) (lf 107764085456946) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730837) (lf 1008923970718318616) (lf 121508719730837) (lf 121508719730837)) (node (lf 15503794375) (lf 900822184887844922) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 97865930522636) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 1098979471933636664) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 8707854109065387671632) (lf 13221568645)) (node (lf 4094009357) (lf 8265123215508996046876) (lf 4094009357) (lf 4094009357)) (node (lf 123709085524113) (lf 1135030259722092640) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 8707709960891962720276) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1008885487811067920) (lf 1187857) (lf 1187857)) (node (lf 12416639127) (lf 1134999473396514856) (lf 12416639127) (lf 12416639127)) (node (lf 1108003719927611542) (lf 990907373118521426) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719085) (lf 990895278289027108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 837764092583575576) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810925) (lf 102262098051124) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589652176) (lf 9002893888271801679880) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408153) (lf 11946229810) (lf 3408153) (lf 3408153))) (node (node (lf 778263) (lf 7895963154052764991516) (lf 778263) (lf 778263)) (node (lf 57729796874249) (lf 8265105217603160948794) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8117414146134136815628) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 9002920938456868274236) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852209159) (lf 900799095143333904) (lf 1062970465587101788) (lf 40133852209159)) (node (lf 4362444817) (lf 9297933724652820332584) (lf 4362444817) (lf 4362444817)) (node (lf 133605092909203) (lf 909804096918732812) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 111060607123476) (lf 2039929) (lf 2039929))) (node (node (lf 114359947894924) (lf 1116971880478670864) (lf 114359947894924) (lf 114359947894924)) (node (lf 66524279136281) (lf 7896026213243641315372) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 8707493781512778776584) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 990906273405468708) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 123151745187864) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 963886874261880884) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 7305793459875714990136) (lf 3260709) (lf 3260709))) (node (node (lf 6510092321) (lf 9150359765465805717532) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 1008923970718318656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554371768492) (lf 7748569336651822268428) (lf 138554371768492) (lf 138554371768492)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 756683911430455428) (lf 9150287701274697891856) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102266796662930) (lf 7822257249148155150376) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327672045589) (lf 107758515421220) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200461496) (lf 134150351650836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1220629) (lf 8265123208911926280208) (lf 1220629) (lf 1220629)) (node (lf 16644513960) (lf 1135001672419377196) (lf 16644513960) (lf 16644513960)) (node (lf 8389369941) (lf 882780298319003656) (lf 8389369941) (lf 8389369941)) (node (lf 8658067521) (lf 6936804531906789441586) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663780156267462668) (lf 117653516058648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377215173) (lf 1135043453861691444) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 8707773031077955321912) (lf 3359035) (lf 3359035))) (node (node (lf 12282306695) (lf 819740901605031964) (lf 12282306695) (lf 12282306695)) (node (lf 5436383245) (lf 963880278936961096) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 882786895388770324) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 120959433146436) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 8707800062571324244042) (lf 1089541)) (node (lf 1925293) (lf 900805694897848348) (lf 1925293) (lf 1925293)) (node (lf 5436416017) (lf 8265123247394833252438) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 7231952420594004721684) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95117487743115) (lf 7895981161854204739600) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 9298113868637915480104) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 13154115652) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 891813885987192868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 92362466721816) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 1135001672419770412) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 7305757404690416893960) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178761) (lf 108863597101106) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 123152819290136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 102262098100282) (lf 14430036103) (lf 14430036103)) (node (lf 108807456308923179341512744) (lf 7231952416195958210572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 107764756545596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 4496818228) (lf 120960372670546) (lf 882786900221427845)) (node (lf 59927477723173) (lf 9298167905236374257692) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 74773166325768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7748515297854340235284) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 819734301314039824) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388695) (lf 94562295382060) (lf 16577388695) (lf 16577388695)) (node (lf 104576584825608357357895706) (lf 852063) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653501) (lf 909834881834975268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428896601853558792) (lf 963864884028997656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 95509714830349899516968988) (lf 116553870213172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140752589553824) (lf 891787499989942280) (lf 140752589553824) (lf 140752589553824)) (node (lf 3375389) (lf 8707854092572713254962) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 9150341751067296202780) (lf 1269911) (lf 1269911)) (node (lf 114912455614661) (lf 954873077803057216) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194661) (lf 7674728317161321299980) (lf 7584194661) (lf 7584194661)) (node (lf 3342673) (lf 8707800054874742849596) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926082057) (lf 1008885487810838544) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583834153) (lf 900812289283096616) (lf 7583834153) (lf 7583834153)) (node (lf 8929188018558074372242) (lf 76972794044428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 7748569341049868779540) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 8265042144118633463824) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 9297978762848117375020) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869909) (lf 6936642379230459625480) (lf 6241869909) (lf 6241869909)) (node (lf 1007711) (lf 14093533220) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 100059853537304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 1135023662652096564) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 1098953083654569992) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3457325) (lf 107764488110136) (lf 3457325) (lf 3457325))) (node (node (lf 123156108116112) (lf 85766202359836) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436432453) (lf 1117015860944044096) (lf 5436432453) (lf 5436432453)) (node (lf 62129722695761) (lf 8707800028486463782924) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277149) (lf 111063828348996) (lf 3277149) (lf 3277149)))) (node (node (node (lf 900812294115631236) (lf 6862945479326081286160) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1089973376620322962) (lf 9297996775047603634216) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510330785989) (lf 120952655151140) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 1062930883168501780) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1134986279256981520) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 9150485875051465343020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726983196) (lf 9127100424) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8657969249) (lf 8117396152626348228658) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230805) (lf 136347495432216) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276696404162) (lf 100063074844726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 846753699786424332) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8707800052675719594040) (lf 3522875) (lf 3522875))) (node (node (lf 126456052383878) (lf 8264979100320919928860) (lf 126456052383878) (lf 126456052383878)) (node (lf 7315628101) (lf 9298140907827865796680) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 9932406804) (lf 16846315699) (lf 16846315699)) (node (lf 3309929) (lf 990899677141106756) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 9003074065242245660740) (lf 155653)) (node (lf 31338833158153) (lf 954848888547180572) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802479628) (lf 1135017065582559304) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727597867093) (lf 6936777493816350752788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 8043537100045640073232) (lf 1269899) (lf 1269899)) (node (lf 33538661834789) (lf 1008898681950699560) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 1062950674377728056) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 882803388063301668) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 819740897712504856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685107355) (lf 9298113870836938735660) (lf 12685107355) (lf 12685107355)) (node (lf 121510733455517) (lf 97865662087176) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018081) (lf 7453331380370105925682) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638229) (lf 109958679560216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 900819988549009462) (lf 1630279) (lf 1630279)) (node (lf 2023655) (lf 990868890009763852) (lf 2023655) (lf 2023655)) (node (lf 3440961) (lf 120958627840056) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8707854105766852788298) (lf 1409392645)) (node (lf 1925307) (lf 954848890426392604) (lf 1925307) (lf 1925307)) (node (lf 53331750363153) (lf 9150593984532266614870) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461525) (lf 828743702276407316) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95118293049477) (lf 9297933711458680799248) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 8265123222106065813544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 13288333382) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 1062950674377408548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 963862685005709336) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 1008906378532012084) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695248) (lf 9002857859474782650376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293453) (lf 114361155321906) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 6346436651858344083484) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 900822187572265018) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 828739304229896204) (lf 7315742795) (lf 7315742795)) (node (lf 3375433) (lf 7674737350748855124028) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122439) (lf 702640708586242064) (lf 1062964968028962898) (lf 1122439)) (node (lf 15906349229) (lf 7379472340983537303592) (lf 15906349229) (lf 15906349229)) (node (lf 120410953392339) (lf 9127583752) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 9002893894868871446548) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 837748703044780048) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813337) (lf 1008900880973856812) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 630578717038575624) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 1098986069003108388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107144219) (lf 1135001672419213336) (lf 6107144219) (lf 6107144219)) (node (lf 103916332482716) (lf 136347495432244) (lf 103916332482716) (lf 103916332482716)) (node (lf 942183) (lf 8117504215927661133832) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 7231970454783723536440) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 774704902110019612) (lf 4362346525) (lf 4362346525)) (node (lf 936859236700815496) (lf 1117002666804314176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 9002893890470824935436) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293523) (lf 129754989428796) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92918464454791) (lf 6346382602065745772560) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 1116985074618105896) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 891794096455729172) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 115458653700116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 954842293356625936) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 900814488306450476) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 8117233999950018412552) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 16375513124) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1116992771199516696) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 119854284357684) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 7305577262904345001996) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 7674737348549831868472) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414894044227608610) (lf 85769423585308) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315480645) (lf 7896161336625625464904) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184976) (lf 990868890815528972) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440993) (lf 114362363281476) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 120959567364166) (lf 1106053)) (node (lf 7046897705) (lf 85769423683612) (lf 7046897705) (lf 7046897705)) (node (lf 13960298694) (lf 8265123246295321624660) (lf 13960298694) (lf 13960298694)) (node (lf 112434676557187077582389332) (lf 7674647256766074994708) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140957195) (lf 9297915697060171284496) (lf 1140957195) (lf 1140957195)) (node (lf 64324987412517) (lf 7822320299542938452008) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 12617244732) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298289549712696230074) (lf 11945787428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 963856087935844376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16845856923) (lf 8265123224305089069100) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 7231952413996934955016) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 846774593460338738) (lf 3219847) (lf 3219847))) (node (node (lf 121508719763613) (lf 116555749425176) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736542807803314182) (lf 8265105215404137693238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500754985) (lf 6789203536828359393292) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 8707854095871248138296) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 13959495760) (lf 4630814725)) (node (lf 4094009381) (lf 8265105201110486532124) (lf 4094009381) (lf 4094009381)) (node (lf 15101206729) (lf 9150593986731289870426) (lf 15101206729) (lf 15101206729)) (node (lf 1117027414004498644) (lf 7674692292762348781588) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 774704907479523466) (lf 900799095143563280) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512784544570728470) (lf 9150593959243499175976) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 118211594469526) (lf 990902975072010314) (lf 118211594469526) (lf 118211594469526)) (node (lf 139105067180253) (lf 909830483788398628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13745439023113) (lf 1134999473395925016) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311917) (lf 900822184887795764) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450596896) (lf 107761266884616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293461) (lf 115460666966066) (lf 3293461) (lf 3293461))) (node (node (lf 516123) (lf 756690503600504860) (lf 516123) (lf 516123)) (node (lf 57729796874309) (lf 954865383100809274) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250187) (lf 7453331359479384997900) (lf 16846250187) (lf 16846250187)) (node (lf 3539273) (lf 111063291478076) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1630343) (lf 819734300642705424) (lf 15838576744) (lf 1630343)) (node (lf 4362444841) (lf 8264916056523206393896) (lf 4362444841) (lf 4362444841)) (node (lf 120410819158163) (lf 666609717040283660) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 8707754996888236507156) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662154376) (lf 963849490866372624) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023607) (lf 819749694476828716) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820175514) (lf 7453115184498247565320) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513899808129212) (lf 1062960569982205988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550643867) (lf 109955995041816) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429847708) (lf 109958679560244) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925349) (lf 120955406614536) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 846777891995222072) (lf 3178789) (lf 3178789))) (node (node (lf 6509830169) (lf 8043555121041219354652) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1117009263874179136) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 8117477196528920117260) (lf 130307833233580) (lf 130307833233580)) (node (lf 3359063) (lf 9003002003250161090620) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499205) (lf 7822122127965194256400) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816619585683) (lf 9150404808059149271080) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 990873288258060308) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 120956211920916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 8265105194513416765456) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 1008900880973955116) (lf 16644513974) (lf 16644513974)) (node (lf 8389402717) (lf 801715503818375176) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 129749620686884) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 1116994970222805016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5704851525) (lf 1135030259721961524) (lf 5704851525) (lf 5704851525)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 111063023042616) (lf 3424567) (lf 3424567))) (node (node (lf 1499305) (lf 819740898383806492) (lf 1499305) (lf 1499305)) (node (lf 7315480589) (lf 9298113886230101524552) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 801722100888141844) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 115461874925636) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 114362765934666) (lf 1204359)) (node (lf 12349415560) (lf 7896107269240841109532) (lf 12349415560) (lf 12349415560)) (node (lf 1712209) (lf 9298167936022699835476) (lf 1712209) (lf 1712209)) (node (lf 112434676543674628493180980) (lf 8707664924895688933396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3020136461) (lf 774698305040252944) (lf 3020136461) (lf 3020136461)) (node (lf 64325524332597) (lf 8265096200508301541416) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098995421161226388) (lf 909834883244310596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 1098976173398310948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747780) (lf 1116978477548142616) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738222026797) (lf 9150593961442522431532) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 828737105206640648) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3318163) (lf 882803390479368242) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730829) (lf 1008926169741606936) (lf 121508719730829) (lf 121508719730829)) (node (lf 13490512007) (lf 954865381221597242) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 8117369110137863028748) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293509) (lf 9003074058645175894072) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 1062963868517335120) (lf 10000375941)) (node (lf 7315365933) (lf 981870488190664732) (lf 7315365933) (lf 7315365933)) (node (lf 123159329702032) (lf 1135043453861691504) (lf 123159329702032) (lf 123159329702032)) (node (lf 8121147507) (lf 9002857866071852417044) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973581) (lf 79172353818640) (lf 1140973581) (lf 1140973581)) (node (lf 16577405111) (lf 9298275998224501112872) (lf 16577405111) (lf 16577405111)) (node (lf 1794139) (lf 115455701016658) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 103361072824356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 94562295316504) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 1116994970222805044) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709823778976) (lf 7453376393276635529224) (lf 123709823778976) (lf 123709823778976)) (node (lf 3424537) (lf 129754318340146) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 8043537106642709839900) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532530700077023300) (lf 1008908578629353530) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7584194667) (lf 8707709956493916209164) (lf 7584194667) (lf 7584194667)) (node (lf 3211601) (lf 114361826410556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666230281) (lf 954842291477086224) (lf 9003074078436385194076) (lf 22541666230281)) (node (lf 7583834157) (lf 819747494782468136) (lf 7583834157) (lf 7583834157)) (node (lf 133605361344659) (lf 945832893937762316) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393833) (lf 8117477200926966628372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114359947894920) (lf 1134986279256588304) (lf 114359947894920) (lf 114359947894920)) (node (lf 35737953542185) (lf 8264961094718503436332) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321755) (lf 666607514057605128) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 114356189265956) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 7516618776) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1008922871206674484) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 8707854069482969071624) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7453367412465659838520) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 9297933718055750565916) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 1008926169741606976) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 114358605185036) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 108864805060676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 9297861653864642740240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133053390700723) (lf 8264979106917989695528) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135043605) (lf 111057050353700) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 990873288862040084) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 981863891120898064) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 7822320301741961707564) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 909801896485879816) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 7231952437086679138354) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736230924) (lf 119852807749656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111478853765) (lf 900819985864589366) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 9002920936257845018680) (lf 3391803) (lf 3391803))) (node (node (lf 1499271) (lf 837755296893321244) (lf 1499271) (lf 1499271)) (node (lf 7315628113) (lf 8265123239698251857992) (lf 7315628113) (lf 7315628113)) (node (lf 16577880275) (lf 891794094777729044) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 13154189380) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 120959835799626) (lf 872488965)) (node (lf 12550774923) (lf 9150485866255372320796) (lf 12550774923) (lf 12550774923)) (node (lf 7584096337) (lf 981902374027870294) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 7674674278363839266836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95118293049483) (lf 8043555114444149587984) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661720085) (lf 8043744278822639026216) (lf 33538661720085) (lf 33538661720085)) (node (lf 12617996332616565440534) (lf 990899676537126980) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658419772) (lf 936849882931986468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659603) (lf 819747494782369816) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504349) (lf 100059853537332) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 7674692286165279014920) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 8707755013380910923826) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1117015860944044056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 1116994970222854202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 7453313345080875483148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227975) (lf 8117450201319434911804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 116553870114851) (lf 14093713490) (lf 1105927)) (node (lf 59926403915789) (lf 1116978477548830748) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 882780300131205128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 107762072190996) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 7379517363785671557136) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277846) (lf 900814488306352172) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439179) (lf 15838576735) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 936856480001851428) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428900450345598984) (lf 981879282806915096) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399599773) (lf 117653516058676) (lf 103916399599773) (lf 103916399599773)) (node (lf 843877) (lf 111059801817096) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 9003001997752602951730) (lf 3391773) (lf 3391773))) (node (node (lf 10738679958) (lf 9297915703657241051164) (lf 10738679958) (lf 10738679958)) (node (lf 110514274869385) (lf 963880277192015936) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533805) (lf 107761535320076) (lf 8389533805) (lf 8389533805)) (node (lf 3162451) (lf 9002947960054632546364) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79790579942186610048679940) (lf 79172353589264) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583637521) (lf 954855485616848936) (lf 7583637521) (lf 7583637521)) (node (lf 8929206032956583854226) (lf 1062926485121916940) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 114359142055956) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 900799097828081680) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 837764092986343468) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 7231790284410349322248) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 115455700910116) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 900819985864507416) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 981902372551442484) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 666609713080860684) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 8117450199120411656248) (lf 3506477) (lf 3506477))) (node (node (lf 303139) (lf 900805692213329948) (lf 303139) (lf 303139)) (node (lf 6241787979) (lf 1135030259721961536) (lf 6241787979) (lf 6241787979)) (node (lf 7584194665) (lf 120955675049996) (lf 7584194665) (lf 7584194665)) (node (lf 3293533) (lf 8117477227315245695044) (lf 3293533) (lf 3293533)))) (node (node (node (lf 5033271307) (lf 756683906530738192) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286643) (lf 900812289283194920) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206611) (lf 882803389875388466) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599027) (lf 1098959680724336660) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 9298275985030361579536) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091610) (lf 9298059827641410191404) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123709890978005) (lf 990866690986508296) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969217) (lf 828760194950823986) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 138546787123224) (lf 103914386186381) (lf 103914386186381)) (node (lf 954873085387358340) (lf 1116992771199598646) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986815079) (lf 882782497342259212) (lf 7986815079) (lf 7986815079)) (node (lf 3277117) (lf 9002947957855609290808) (lf 3277117) (lf 3277117))) (node (node (lf 1384489) (lf 837755300114546716) (lf 1384489) (lf 1384489)) (node (lf 6241689613) (lf 1008916275210747976) (lf 6241689613) (lf 6241689613)) (node (lf 16309182643) (lf 81370840072212) (lf 16309182643) (lf 16309182643)) (node (lf 3195245) (lf 8707854102468317904964) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 114362497499206) (lf 90119)) (node (lf 57728185999397) (lf 963856087936139292) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285802430476) (lf 9298276015816687157320) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727597867061) (lf 7231925398996240449556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 8264898028930557345808) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 92366493450280) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 882808887433527356) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315707) (lf 891810587452260388) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525670547) (lf 85766202163224) (lf 117108525670547) (lf 117108525670547)) (node (lf 16845873339) (lf 8043744281021662281772) (lf 16845873339) (lf 16845873339)) (node (lf 139103053766813) (lf 801715507442368520) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304157634784) (lf 7674692309255023198258) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 121506840682645) (lf 1117002666804314136) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883271) (lf 9150485880549023481910) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892551) (lf 76972793561100) (lf 1892551) (lf 1892551)) (node (lf 3473729) (lf 12348883000) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 115462680232016) (lf 2483134469)) (node (lf 1925259) (lf 9150539909450900865052) (lf 1925259) (lf 1925259)) (node (lf 62127843385361) (lf 9298167937122211463254) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298276040563618513108) (lf 8707691946493453205524) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6346382602072256233604) (lf 819734300642934800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437260579666835947542) (lf 981877085260431400) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 135804116164759) (lf 108858631249990) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245805) (lf 1098979471933243428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 1008898681950502936) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 100063074762804) (lf 35738221977629) (lf 35738221977629)) (node (lf 12986944728738600452128) (lf 7305793433487435923464) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 936846586007912498) (lf 3457297) (lf 3457297))) (node (node (lf 778273) (lf 756690502795198492) (lf 778273) (lf 778273)) (node (lf 57729796874311) (lf 9150485882748046737466) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 8707691942095406694412) (lf 16846266603) (lf 16846266603)) (node (lf 3408201) (lf 108864268189756) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355786375) (lf 756683904919994384) (lf 14764802140) (lf 13355786375)) (node (lf 15906218125) (lf 7822194198753371848744) (lf 15906218125) (lf 15906218125)) (node (lf 133605092925651) (lf 990866691188293640) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 7453376399873705295892) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697043081) (lf 9297996761853464100880) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136309) (lf 94565516607532) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 6936606350433440595976) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 13288128548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 100059182432280) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198956) (lf 138546787123252) (lf 138551150198956) (lf 138551150198956)) (node (lf 942187) (lf 936823496263729160) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 7674692312553558081592) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 7379472334386467536924) (lf 6509830173) (lf 6509830173)) (node (lf 110514207752328) (lf 1135017065582231616) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127590573) (lf 108861046964236) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342675) (lf 134153036005436) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110510650499207) (lf 702640710196887568) (lf 110510650499207) (lf 110510650499207)) (node (lf 32439284441139) (lf 1134999473396023336) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 909808494965243924) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 8117513229723985657876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 9150539902853831098384) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 954857684640202796) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 666607518621007880) (lf 6510321749) (lf 6510321749)) (node (lf 2056439) (lf 120953259130916) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 102258876825624) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 1117012562409111604) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 7453151215494289850380) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 108863999754296) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 1116978477548339228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033730061) (lf 8265096218100487585864) (lf 5033730061) (lf 5033730061)) (node (lf 7852679251) (lf 8707854071681992327180) (lf 7852679251) (lf 7852679251)) (node (lf 3473761) (lf 8117504248913009967172) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 13288407110) (lf 1138821)) (node (lf 7046766601) (lf 1116978477548437532) (lf 7046766601) (lf 7046766601)) (node (lf 1704138) (lf 981901274516242516) (lf 1704138) (lf 1704138)) (node (lf 112434676557187077582389300) (lf 97866467393556) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1946263563) (lf 774698304234946576) (lf 1946263563) (lf 1946263563)) (node (lf 64324987412501) (lf 8265042157312772997160) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 990895278490615868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 990889780730806308) (lf 2072701) (lf 2072701))) (node (node (lf 116558702747794) (lf 981870486713761816) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126003273486450842) (lf 981879284283686956) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 7674674271766769500168) (lf 139103053717661) (lf 139103053717661)) (node (lf 3252619) (lf 8707709977384637136946) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 1117009263874179096) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 8265123229802647207990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 6936777489418304241676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 9003002001051137835064) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 129756331606096) (lf 9463472261)) (node (lf 3020201997) (lf 963856089681149980) (lf 3020201997) (lf 3020201997)) (node (lf 14027399313) (lf 9298167939321234718810) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980628) (lf 103364025614356) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 774704907278172292) (lf 954842291477315600) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416639155) (lf 9298167911833444024360) (lf 12416639155) (lf 12416639155)) (node (lf 135254360342678) (lf 13959422032) (lf 135254360342678) (lf 135254360342678)) (node (lf 139105067180221) (lf 936852081955274788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759301653) (lf 94561490010136) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723839311901) (lf 954865381221548084) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890896033) (lf 882780300735184904) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326229) (lf 945853785262669874) (lf 3326229) (lf 3326229))) (node (node (lf 778267) (lf 7379454319987958022172) (lf 778267) (lf 778267)) (node (lf 44535120437257) (lf 9150539925943575281722) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056427) (lf 7674692288364302270476) (lf 2056427) (lf 2056427)) (node (lf 3244363) (lf 8117477222917199183932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 837748699420622864) (lf 16375513192) (lf 1122313)) (node (lf 3020234769) (lf 774711502401011752) (lf 3020234769) (lf 3020234769)) (node (lf 133605361377491) (lf 76972189581324) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 9002902902068126203924) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155217544) (lf 1008885487811166224) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772715033) (lf 7379517379178834346028) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126020317460381850) (lf 76974940848136) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9335178535360133824700) (lf 945870276460675108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698127515) (lf 116553870114840) (lf 14698127515) (lf 14698127515)) (node (lf 138551150084252) (lf 1117002666804314164) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990885) (lf 9127657480) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8707709980683172020280) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 8264916049926136627228) (lf 4362346513) (lf 4362346513)) (node (lf 7181393995) (lf 1135023662652096576) (lf 7181393995) (lf 7181393995)) (node (lf 138554371817644) (lf 909804097522712588) (lf 138554371817644) (lf 138554371817644)) (node (lf 3408215) (lf 1062952873401057340) (lf 3408215) (lf 3408215)))) (node (node (node (lf 110512261111941) (lf 7895909104260166680592) (lf 110512261111941) (lf 110512261111941)) (node (lf 133602945163411) (lf 837761893963087912) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 1062930883168428052) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905708437688) (lf 9932963860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161436819) (lf 963849492611383312) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475176) (lf 94565516705836) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321693) (lf 828737101985251336) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 134148204068900) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 109955995140120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6778593349) (lf 136347495825460) (lf 6778593349) (lf 6778593349)) (node (lf 7852564517) (lf 8117234002149041668108) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 8117477220718175928376) (lf 3506487) (lf 3506487))) (node (node (lf 1384583) (lf 7379517370382741323804) (lf 1384583) (lf 1384583)) (node (lf 6241787973) (lf 8043744296414825070664) (lf 6241787973) (lf 6241787973)) (node (lf 16846332147) (lf 828743699055018004) (lf 16846332147) (lf 16846332147)) (node (lf 3162467) (lf 8117513256112264724548) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 8117504252211544850506) (lf 1204363)) (node (lf 1532077) (lf 8043681221830785957916) (lf 1532077) (lf 1532077)) (node (lf 6510223433) (lf 1117009263874408532) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187076642734132) (lf 9002812830075578630164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 80999653353768227677749252) (lf 7379472327789397770256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 954855487496159272) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 936856481008582724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 846777889042399268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 1134992876326060056) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 9298167914032467279916) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 9002839845076273135624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326211) (lf 8707746006181656166450) (lf 3326211) (lf 3326211))) (node (node (lf 6936696433977169445004) (lf 119854284357656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023060679) (lf 963872580610555962) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 801717706465624076) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342661) (lf 7453367414664683094076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 136352529055768) (lf 1098992666073170000) (lf 13221601413)) (node (lf 7315234829) (lf 9298140883638609985564) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 630578720997998600) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973577) (lf 1116971880478572560) (lf 1140973577) (lf 1140973577)) (node (lf 12282388631) (lf 819749693805723692) (lf 12282388631) (lf 12282388631)) (node (lf 51133398278219) (lf 1062964968028889170) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 1062952873400696868) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330320810210796666888) (lf 900814488306286616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570745373) (lf 1135009369000722484) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589652128) (lf 7674737322161552801800) (lf 140752589652128) (lf 140752589652128)) (node (lf 3490073) (lf 134152364916786) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 8264898035527627112476) (lf 1319067) (lf 1319067)) (node (lf 12101424440460528091144) (lf 9298167921729048674362) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8389501035) (lf 9002857861673805905932) (lf 8389501035) (lf 8389501035)) (node (lf 3244369) (lf 8117504244514963456060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852274697) (lf 963849490866044944) (lf 1099008059235991656) (lf 40133852274697)) (node (lf 7583670289) (lf 837761893560385576) (lf 7583670289) (lf 7583670289)) (node (lf 8929206034056162730178) (lf 9396019212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440295481) (lf 8707773011286746021908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1204243) (lf 7822320286348798918672) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 819749697698054188) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057755) (lf 6567707497755597504520) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 1062963868517138468) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 136347495333912) (lf 14698111115) (lf 14698111115)) (node (lf 4362575929) (lf 116555749425204) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 9003001974662858768392) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245))) (node (node (lf 15100813469) (lf 819740897712701468) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 1117012562409111616) (lf 14698504331) (lf 14698504331)) (node (lf 62129856946281) (lf 8117504218126684389388) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 891820485338775620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900812293645844612) (lf 6346436645261274316816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133053122240658) (lf 837761897184313384) (lf 133053122240658) (lf 133053122240658)) (node (lf 12544308438262509879316) (lf 115455096930340) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615707) (lf 8707854076080038838292) (lf 8389615707) (lf 8389615707))) (node (node (lf 46730922074131) (lf 1008885488885170192) (lf 46730922074131) (lf 46730922074131)) (node (lf 11584834534455804051482) (lf 8265042159511796252716) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725718556701) (lf 936823494652755976) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 7674674294856513683506) (lf 8658034785) (lf 8658034785))) (node (node (lf 86322065875085) (lf 123151745286168) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 954863182198341686) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 801717702841630732) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 114361557975096) (lf 3440955) (lf 3440955))) (node (node (lf 1892535) (lf 7379535384781250838556) (lf 1892535) (lf 1892535)) (node (lf 6241787917) (lf 981894677446475848) (lf 6241787917) (lf 6241787917)) (node (lf 16577880243) (lf 909808493555646484) (lf 16577880243) (lf 16577880243)) (node (lf 3178857) (lf 129755526299716) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 13556842570) (lf 1409359877)) (node (lf 15772115117) (lf 9298059818845317169180) (lf 15772115117) (lf 15772115117)) (node (lf 6510223377) (lf 9150566962934502342742) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 7748461254658811691028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720901) (lf 8264916043329066860560) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299813) (lf 8265105207707556298792) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248672278) (lf 107759119622212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658288700) (lf 12348489764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 92363272028184) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 900819985864507444) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 103363220307976) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 9002902918560800620594) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 136347495825432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 1135009369000771642) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 7674674273965792755724) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260743) (lf 882808888037507132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 117660831105088) (lf 129756465823826) (lf 4764803079)) (node (lf 59927477723149) (lf 774711498374479912) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 891787499385962504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 8117450179329202356244) (lf 16712130803) (lf 16712130803))) (node (node (lf 5435957257) (lf 819734304535265296) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 954857684640104492) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 16375513183) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 13153894436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345582600) (lf 1008900880973791256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139100906021037) (lf 119852807749684) (lf 139100906021037) (lf 139100906021037)) (node (lf 876645) (lf 8707773004689676255240) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 1062947375842918450) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 774704901304713244) (lf 1318945) (lf 1318945)) (node (lf 114912455614601) (lf 981894675969933376) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194605) (lf 8117450174931155845132) (lf 7584194605) (lf 7584194605)) (node (lf 3195219) (lf 9002956967253887303740) (lf 3195219) (lf 3195219)))) (node (node (node (lf 79791760605864921497911300) (lf 1116971880478343184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583834129) (lf 963862685005807656) (lf 7583834129) (lf 7583834129)) (node (lf 8929206034056095482002) (lf 81370236092436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 936830093333495828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 9150485859658302554128) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 7822257251347178405932) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398294557) (lf 7305577260705321746440) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 14764703780) (lf 974943) (lf 974943))) (node (node (lf 15944730714125) (lf 954863182198259736) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 1008923970718318644) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 6567707499954620760076) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 882806689014251576) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 954848888547082268) (lf 417827) (lf 417827)) (node (lf 7315529803) (lf 136347495825472) (lf 7315529803) (lf 7315529803)) (node (lf 7584194641) (lf 9396092940) (lf 7584194641) (lf 7584194641)) (node (lf 3318163) (lf 909834883848290372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 7379454313390888255504) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 954855485616947240) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785941) (lf 11946156082) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 9003074038853966594068) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 756690501989793816) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 8265096202707324796972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218715) (lf 74773770305544) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657838145) (lf 8707691962986127622194) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230797) (lf 954873077803057176) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 1135007169977516086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 909804095509135372) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 115461069619256) (lf 3350935) (lf 3350935))) (node (node (lf 3825541157) (lf 9150422815860589019164) (lf 3825541157) (lf 3825541157)) (node (lf 7315431437) (lf 9150593976835685220424) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 1062930883167944724) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3244397) (lf 9003002007648207601732) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 936857581124190278) (lf 155655)) (node (lf 57727112224777) (lf 981870486714056732) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415751) (lf 8265105231896812109908) (lf 14027415751) (lf 14027415751)) (node (lf 66528305913909) (lf 7305712375291212873748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1663115) (lf 756683909751963664) (lf 1663115) (lf 1663115)) (node (lf 64325524299827) (lf 1116985074618204200) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330671253) (lf 909830485197799484) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 909824986230177828) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670533) (lf 900805692213133336) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824091) (lf 8265105209906579554348) (lf 12550824091) (lf 12550824091)) (node (lf 139103322218709) (lf 9002812823478508863496) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 103366038880306) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 981901273039798296) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504451858498) (lf 8265096208204882935862) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129454243913) (lf 1062926485121433612) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506497) (lf 129754720993336) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 8707809073069113884752) (lf 2483200005)) (node (lf 128655344107658) (lf 9298113862040845713436) (lf 128655344107658) (lf 128655344107658)) (node (lf 62128917192721) (lf 1135024762163953750) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135043461982863588) (lf 9002839851673342902292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 837748699420852240) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544570728498) (lf 9298140890235679752232) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804116066455) (lf 945866978798223434) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245789) (lf 882808885621522468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 92366493253656) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 1116992771199516724) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 7453367386077380771848) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 8707800049377184710706) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 6715371533333206204444) (lf 221207) (lf 221207)) (node (lf 44535120453641) (lf 9298059835337991585850) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 9002839847275296391180) (lf 15906726091) (lf 15906726091)) (node (lf 3424585) (lf 8117459208518689669180) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1237127) (lf 774698303697911824) (lf 129757136912476) (lf 1237127)) (node (lf 130304812884109) (lf 7895981175048344272936) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211795902611) (lf 74773770788872) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 7674737328758622568468) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817677) (lf 900799095143661584) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953558569) (lf 1116987273641361452) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020867820241098) (lf 7231754255613330292744) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131196) (lf 1098987168514752548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361555) (lf 102258474123288) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198940) (lf 954873077803057204) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 103366441533496) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 7822194192156302082076) (lf 2214797329) (lf 2214797329)) (node (lf 114362699792520) (lf 1008922871206674496) (lf 114362699792520) (lf 114362699792520)) (node (lf 138554371817700) (lf 7674755338759085572108) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391829) (lf 990895279094595644) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261111943) (lf 702640711002193936) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031301390908245950482) (lf 819747495453573160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 945837291984273428) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477940) (lf 8707809040083765051412) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 9298113855443775946768) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 963864884029161516) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057749) (lf 8707529810309797806088) (lf 68725987057749) (lf 68725987057749)) (node (lf 17181917430) (lf 1062970465587003428) (lf 17181917430) (lf 17181917430))) (node (node (lf 51131384569869) (lf 900822184887795736) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 123152819290164) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 7674512144379207122956) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 891813888269008952) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414891845003001860) (lf 1134992876326256668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315628107) (lf 954873079682203720) (lf 7315628107) (lf 7315628107)) (node (lf 7852679219) (lf 9003001976861882023948) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 936856481612562500) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 129755660517446) (lf 1204357)) (node (lf 10920940896786378424328) (lf 1134992876326354972) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1704134) (lf 1008922872280514644) (lf 1704134) (lf 1704134)) (node (lf 112434676557187077582258228) (lf 8117369114535909539860) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1946296333) (lf 6715389541134645952528) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286629) (lf 900812291967615016) (lf 33538930286629) (lf 33538930286629)) (node (lf 990909030104334484) (lf 1062952873400983612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727732084845) (lf 97863514603556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 116558232961156) (lf 1008892084880637976) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 9298140892434703007788) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 101164197019656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3285391) (lf 9002857882564526833714) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 981902372551442456) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430052551) (lf 1008906379606097974) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 7674647252368028483596) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 1062950674377801784) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 134154378182736) (lf 10000343173)) (node (lf 7315234853) (lf 9298122869240100470812) (lf 7315234853) (lf 7315234853)) (node (lf 15101206673) (lf 1117012562409291866) (lf 15101206673) (lf 15101206673)) (node (lf 1135043461982748884) (lf 846758100785922068) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 774704907479523460) (lf 981863889644191760) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802102669491) (lf 1116985074618597416) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360244374) (lf 14093639762) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105067049149) (lf 12616957988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18143619751945) (lf 819749693805658136) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661785629) (lf 1008908577555300404) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 8707745983091911983112) (lf 141302345474209) (lf 141302345474209)) (node (lf 3375385) (lf 120958225186866) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 7822176177757792567324) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 9298113878533520130106) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925323) (lf 103363488743436) (lf 1925323) (lf 1925323)) (node (lf 3391821) (lf 8707773033276978577468) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13745036271623) (lf 79169132363792) (lf 134156257230956) (lf 13745036271623)) (node (lf 7583670313) (lf 9150359772062875484200) (lf 7583670313) (lf 7583670313)) (node (lf 120410953375891) (lf 891789698409218060) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 7748542319452104507412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114358941221000) (lf 79172353916944) (lf 114358941221000) (lf 114358941221000)) (node (lf 66524279136297) (lf 7822239236948668891180) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 8117197971152999383048) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 13959299108) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550627475) (lf 117653515960344) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1135017065582231604) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 129751499767816) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 9002857885863061717048) (lf 3227941) (lf 3227941))) (node (node (lf 6509830161) (lf 774704905331245084) (lf 6509830161) (lf 6509830161)) (node (lf 6107521035) (lf 981902372551442496) (lf 6107521035) (lf 6107521035)) (node (lf 1135037413930598572) (lf 8707773006888699510796) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424599) (lf 9003074060844199149628) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110512261177481) (lf 702640714223419408) (lf 110512261177481) (lf 110512261177481)) (node (lf 133603213598867) (lf 7379535391378320605224) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 103360468844580) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477880) (lf 129752305074196) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 9298122862643030704144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 1116987273641459756) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 846751500763168776) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 1099008059235991588) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 116553870213144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 138546787516468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 666609717644263436) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 909828286778523704) (lf 3522871) (lf 3522871))) (node (node (lf 1892521) (lf 7822239228152575868956) (lf 1892521) (lf 1892521)) (node (lf 7315529797) (lf 8265105225299742343240) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 846758097832935444) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 9002956971651933814852) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 873778601320824964) (lf 3506553) (lf 936859780147445834) (lf 873778601320824964)) (node (lf 1417355) (lf 8265042150715703230492) (lf 1417355) (lf 1417355)) (node (lf 7583965257) (lf 1135023662652325972) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028083) (lf 6936804515414115024916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720907) (lf 7822194185559232315408) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 9150539916047970631720) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 13153894463) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68726792364093) (lf 882806686598234148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 774711497837576216) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 1116987273641852972) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 7231970428395444469768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3350935) (lf 9002893911361545863218) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 1117012562409111576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 1008908577555349562) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487820840) (lf 6936804511016068513804) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 7674728343549600366652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 4295393315) (lf 9003074071839315427408) (lf 13221666949)) (node (lf 33538124849165) (lf 1008892085954936860) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618231379) (lf 666607518017028104) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 1134986279256490000) (lf 1140957193) (lf 1140957193)) (node (lf 16577388723) (lf 837764092583641132) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 1098981670956531748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345598996) (lf 954857684640038936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 95509714816837451367415836) (lf 109955995140148) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1153045214430625952) (lf 108860778528776) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522841) (lf 990889781536456754) (lf 3522841) (lf 3522841))) (node (node (lf 1319063) (lf 756690506821730332) (lf 1319063) (lf 1319063)) (node (lf 12101532530700077023240) (lf 1135009369001164858) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68726792478765) (lf 7453367388276404027404) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293521) (lf 936852083566051388) (lf 3293521) (lf 3293521)))) (node (node (node (lf 40134926016521) (lf 981863889643962384) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362412049) (lf 92363272126504) (lf 4362412049) (lf 4362412049)) (node (lf 8043744303020015894674) (lf 990868890211549196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 9002920916466635718676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 8043681215233716191248) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 9150404810258172526636) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 6789068426640514777096) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 1098992666072973348) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 138546787024920) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1117009263874179124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 1062924286098735112) (lf 1990851) (lf 1990851)) (node (lf 3522857) (lf 7748515317645549535288) (lf 3522857) (lf 3522857))) (node (node (lf 15100813457) (lf 837755296490618908) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 123152819290176) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211049) (lf 936825695286984716) (lf 7584211049) (lf 7584211049)) (node (lf 3490139) (lf 7674755369545411149892) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900812294115631238) (lf 756683905725431824) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 133053390676114) (lf 9150422822457658785832) (lf 133053390676114) (lf 133053390676114)) (node (lf 12544308438262509764628) (lf 778276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615675) (lf 9003001981259928535060) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004497941) (lf 1116971880479064080) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091634) (lf 900814490990870572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369885) (lf 945830694041714696) (lf 8389369885) (lf 8389369885)) (node (lf 8658034753) (lf 101167015591986) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186389) (lf 7516717080) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182341) (lf 981884780365217846) (lf 125908377182341) (lf 125908377182341)) (node (lf 134156258156740) (lf 828739301008506892) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506491) (lf 936849884542795832) (lf 3506491) (lf 3506491))) (node (node (lf 15503646855) (lf 7822257242551085383708) (lf 15503646855) (lf 15503646855)) (node (lf 7315529741) (lf 9150566955237920948296) (lf 7315529741) (lf 7315529741)) (node (lf 16846315731) (lf 936830091722522644) (lf 16846315731) (lf 16846315731)) (node (lf 3211625) (lf 134153572876356) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 129755928952906) (lf 2483101701)) (node (lf 15772000395) (lf 8043735265026314502172) (lf 15772000395) (lf 15772000395)) (node (lf 7583965201) (lf 9298140915524447191126) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 101165002326036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95117487743109) (lf 774698308261478416) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325524299797) (lf 963862686750916648) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248573974) (lf 1062957271447494724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 990893079265738788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 900812289282998296) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 954863182198259764) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 8117414143935113560072) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 111062620389426) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 138546787516440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 7822320309438543102010) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205353373736) (lf 101164465455116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293511) (lf 8707746011679214305340) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 1008923970718318659) (lf 134154512400466) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 6715389554328785485864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102158438020455122562727954) (lf 945830694914506760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 882786897804951572) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 837748699823554576) (lf 5436088337) (lf 5436088337)) (node (lf 35737953558581) (lf 963864884029063212) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 1062970465587028060) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527037) (lf 107759119400996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 94565516541976) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 123151745286196) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 9002920909869565952008) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 1098976173398753330) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 6715389547731715719196) (lf 2214830105) (lf 2214830105)) (node (lf 114912455598217) (lf 1008916274136809536) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389500973) (lf 882782499758440460) (lf 8389500973) (lf 8389500973)) (node (lf 3227987) (lf 120958896275516) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79791760605869320014209030) (lf 1134986279256260624) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1369129474045837328) (lf 1008898681950601256) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1744981) (lf 828743701672427540) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 8707800032884510294036) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 9298059812248247402512) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 837764096207568940) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369947) (lf 7453151213295266594824) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 852004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 981884780365135896) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 117655261069364) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 6936642381429482881036) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 8707746009480191049784) (lf 3244337) (lf 3244337))) (node (node (lf 29140078370853) (lf 963856087936040988) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436432397) (lf 138546787516480) (lf 5436432397) (lf 5436432397)) (node (lf 8657969257) (lf 129751768203276) (lf 8657969257) (lf 8657969257)) (node (lf 3375457) (lf 8707773037675025088580) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155211) (lf 7822176171160722800656) (lf 1155211) (lf 1155211)) (node (lf 31339638579221) (lf 963862685005905960) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 882806688410271800) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599003) (lf 828760191729549348) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 774704900767711256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107379) (lf 954857686519414828) (lf 12685107379) (lf 12685107379)) (node (lf 123709890977949) (lf 1062924286098178056) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050873) (lf 9002839868166017318962) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730843) (lf 981894675969933336) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412670170696942895236) (lf 8043681236124437119030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 936825693676011532) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 8117513249515194957880) (lf 3375425) (lf 3375425))) (node (node (lf 2751766537) (lf 9297996768450533867548) (lf 2751766537) (lf 2751766537)) (node (lf 7315628045) (lf 9298167929425630068808) (lf 7315628045) (lf 7315628045)) (node (lf 2007157) (lf 1098959680723779604) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 1062957271447568452) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc7ba4543810e1c3c68790d91f12156c85e8f590ae63a747c3820721ba367c01a870b0e961d5438487170f8a1e5c2a190d71ee91c2e0ed81e503ce08a411c82a1015a3d1c0c68e1e8a8717643878d0f0762153c2a5808707ae12cc86c8f890ab61d343a7870b0e1a1fdc3fe85990b3e15042a1857d1eca012c00b80d507e63e0c25d8f7d087e11ac3018e1f0b82063c878c22901594376103823b03ca1d2c384879721ae0fdc7ba50d7a1ba101c1d48f64a1a71f2c417872ea17b42f47c190d91f12021c3878d0f075e435c3c687090f2e43741f68f74a17b43647c490d3010e1c3c68783af21ae1e3c385871b0f1a1c243dd879721e212cc25d90bd1efa387c2f2843f000e43747ba83f11b3e00cc0c780a701623a74103805ca1e3021c2a7854b07ad434e239846d08ce387c7c18f7d01c6434a86bc55b0a9e152c1b7846d08ce435c1eb50ed840e0792865d0a10f191c3e38790cb1f0e15cc7ac807f010e43c2869c54f0a9a117c23390d2a1cb1b0c2e650cb8b621c3c86c857721961c3c0438f6aa1530d742d185468e1f43647c480430a9e3a7487990ed1eb200c400b90a904021c3a854c5e50bce3df40768ef68ebb1a4c23886128e1f3a748728e1f004e43647c4804321e6076c2ad81e70e9e1c343fe874d0e161fdc3ae90ed1eb200c438790d91f12010c74e90f321da3d642b98f871b3e08ec8728e1f004e076c2ad81e70e9a1c2c3ae90fa8e1f15cc7c3822f0ae63e1c38780a90162176c130470f8ae63e1c86c8f890ab6153c387824108be3d1c1bd86950bb60e7485450e58086153c86c8f891d3a43cc8768f590062005c06a85731f0e076c2ad80e11dee179c87b90e50e961d34384870b0ec21d7413482f321f243ec8528d9f0186060405350fb8062176c13080b1017601cc1df8f74a1f3152c1148226a1cb076c87a8d9f03c608a411c90e51e8d43de1008e9ca1eb076c012823b03d143ce2a782a10516387c77b802f01c2005a876d0d91f12153c2a590ed0e961c243dd90f3005a00bc6cf8e1f07ca0fec2398f6b1f0642f41eb50f3a1da1d4c38987931d3a00ac1ac804321b23e242ad854f002e43ac70f847306de0e741d583a11eea3d9403980c5080e43c66cf90ef87ca3daa875c0d50ea61c4c3c9874b0e121eec1ac90d91f12156c07080e31dee3df42f38467087a0dbc24c90eaa1db3a7401581db0ab608040f350eb8a9e15241ce83a107363d92872d0e5214943a60528175030206ea873c80d0ff943960c380c30149438e14e90e18d2a184a86dc5db0b3143662b88f8721b6436474e85751eb200ac2ad90df1d3a15c41178f86a1b715d47ac857121b63e1a86fc20103c9436e1f183fd1ed602046cf50d98e961c243cb85751eb20d647c290d91c3e436c1f183f907fa0fbc7b58f831b3e3dd40c78033014e031468790dd880e3d942be803d0715436e2ba8f591f0a153c1ce83ab07420ebc7ba8f651a1e01140178017214a032403950d98ea61c4c3c985751eb243641f18f6aa1b315d47ac854f0a96436c86c83d6a1b73a742ba8f5900560d647c2855b06de0fbc1d08f75080e3d9286cc46908de435e7c184bb1ef91c3e150802703b608a412090c11e8e1d4434a870f100e184a86ac64d024e0aea869cf7d0976116a868cf7507563e12867c0b71a1d43361f58d9ea197432c03f8d9ea19715cc1f58f86a19300440068072a18f004400680c500e543162ab854d0701430e23580d9020543062b682a103d142fe3268127095942f625984bb1efa0d7c2f280d9087d42ee08190b98ea21ca63ff8728a16f00d41be50b5823218dc859c13b2163197c857c7350fd2205a661c353022e18e4155865f0ece20bc40741138cfe1322086c113001e043203cc079045e08b46684079998608d467f407780f2002c03b50ada14a0422855c5430b3542a62e090a78a821662852c0df01ba06ea367c1750302026c0dd80dd21491b3636686e10d9d4296053801702ea060483050a3a11e06ea3cfc7dd0f3d42863848796a13f1e5c40d87f48f63200c3d8509586c2425284ec70f0f81426e2be838aa1331c2c3fb50978b36150c30547998e161e6284ac57509160e02849c6f30cb542463f2872590061c922e8c121024a005a2e6c5d10a961732847c123023e005a846c67f211705342645089809607e2843c771105e207a842c0e104e918be0318069002d18a6317854d0c51420e840908305ba0b144ac5083a1022dec1618978a1030b5c15f82d512c541fe77082351b0141f618c8b92a0f717842ee8f8ea0f3038483bc5f104e941d60db81b9033541ce8398f5b07ca3db2839c3e907f63d4a838c149029a0f5a837d06f1ee20ff47a9506f87d60f947af506d87fa3e52835d06b1b660fec7e4506b87fa0fe46d8506987420ebc69b5067855a0baa0f2c1db03c9418e77f906920cd3c168318f0504f60a3c7444f059e0a09f47564d8d9b1a35e41458db4a0d341a475b827d1e1d3bfe77f829304f60a3c749506985020a5c7405067a0ce3bfe77f8287053a39fa77fcea505063bfa833ce951de20a2c7a74fcd8bba17847e6506597f6107446d50639dea3a6c1418f44a0c3011c0dd505f806a0e0282ec0330221416e82d905d0036007c6ad505da0b6334c0128cc0a0b7007401180271985416682c8ddf07f6411a82cc3fd07f2376a82bc1d106ad) (ReplayFast.packedGroup 6 0x1f743e14801900620023d4c8030f511d6640187588f9320543e44765902a1d923e7c8150f9d1e9e40a87a68fff208c41047d590461f523e3c8230f8d1ebe41187ae8ee7208c3b947ef905e1fba38ac82f0e291f4e41787d28f9720bc3e54771905e1dc23b3c82f0ecd1fce3ff88068fb31ffc3ec477b8ffe1dea3dac80d0f691eb640687ac8ebf20343af4721901a1c823d9c81d0f651fb640d87ec8e0f206c38347bb90361eea36fc8330dbd1fc641886de8fdf20b436f45478fde151a3f6c7ed0a8d1d263f985468e8f1fc42a341b38e9206ca3a2c74703651c563a281b280131c5400447118e220022383c7070011461e4178771051a0be22a7c1db0aca153a8c2c037090e0e0217ec35105f90bd61a882f485f30d4417c42fb86a20bea25bc51d096d127628f849c8937147c24d449f8a3e127a21fc35f087d149e28d85268a47146c29145258a3614928bac36122e945c60e89170a2c70d848b1505f86c2417a8a8c36722a1441e2c29106a227073c88950fd86ca43f287ac56921e942f60ea90bca1af0d4486b50c5806a43123fec3610ff942de1b090b6a11b1414846518386ca417a1bfc36106fd0df61b0837c86f70d841bd438186c20e021bcc36106f111561b3845488bb0d9c22e445786ce115a1cdc36307350f5e1b283d688b70d9c22d507186ca41c284ac037212946060168070a2ff04dc8bec7e30e672054399517b81c604428bcc02906dd4476081911d06dd1f463f487d08ed720543b551778e5620228bac573070145ce021804b07890dbe1ac836ea2e3146c37e8526a2df141c29a516d849a093c467516ba2d611ac2338e3aa2d7398c2398fea88b30d9c22c516983860c540a0816c9fdb11ac7f65167838a1fac0b687438f161d0a8b2c1450cf210dc25b452b8a3614aa8b1c03106fd45867f98e6d08de41128afc51b0dea149c32c915d8fc6204e40a8812a2b7146c0e284e90a4d0b3e167915b123a0b2c48d515b85c60b4453342cf85ca0b3c1708958a083010c01780709ffb39dc7fe84692081454e37186e50d8911662fd845894d729ac8a951598292026c0ca51578c920e542574fbd9c663ef42348fa088b303b422c5155878a101c1e44b7b86ca16bc2ac4a6b96f60b7c1648a6a96f72a1c1668b7aa2a7258c49482c712f14546071845aa29f45148a3514d802601c28a5ced908c23af28a4c2790442005a8a3c04303f145162c186e684cf07741334bad944a2eb418a8bcaa2870d9c0718458a2831a04186513f86ce116289ec7f90e3b1f7438e513b8296066a89cc5af010e089a89bc6eb0c0a1a7289ac1d301420342899c5610b3544c68988ff307523f4a898c3af07464032896cd9f026235aa895d12b225a36f41f18de4a25b44ac89683e11b8144be1d7856106dd44b61f3912b9b9e372c1fc8db6a2530fd41f883df1fb5420e841912922562c6c1718b26a2570b241688b42a253420c4aa894505962522893c6e50dc219ba892c6ed0d39448e1f483e51ff51e4e3ee8792a243036401382a108d6430488fd0b902011cae3ee872a8f8315b40ed87c10f761ffc40d8751100a079c1728610a23b1e54396c77d0e59446e2a5854d0d1542262c29088a23303f40b65117885e103288ac6f106ad444e28d86f9084e14a2367c0a10d9d16262b2801f0b11444605786ff0dcd443e0eb80d2a21b085c10c83d68ec3206c3b0510b8b7a16ec58a5003a21615b42b49002a2173b042b28ec2a213156430b85c685530d4c1545107855a4222882c017211e09b415d51039fc60ff46e950ff8ba2005c0a381ba82d7146c294816b20331f8439dc8230e7502be33e867b0ab102ae055800d015d3fa680c8fe921fe3f5a80cd01907ca0f8c6ec5019a0320ff46e351018cfe141436550ff87d60f8c6dc50fd81020f5a87dc6830892132287cc50506821b32879d0f31fd20fec6ec50f387f20ffc6dc50319baa40c41fe8fe4a1d7169c2e550dd8f0e1f9e3f487e6a1b300cc8528016a1af19e40a282f8a17b142429a50a98d121b9a3fec03706f91fde30f86c88f2f17ec0768274833f17ac2ac863f0c5506760ce81b5033d1c6e146847301ae040a38bc56303cd1c3e02e870d8e9a207438d410b82163e122c4c1db0a9f0a7411c81e88a8700cc084410b8e1e343c74e82070a9e150c7b5855b021615cc7c385a3045e07943a7870d0ffa16242ed85c08b1316243878d0f0a9e042c2b98f870a863dac86c8f890d2a3d1c1f582411b3d1c260ad85168c0310c429c45898e1e343c74e82070a9e156c08585731f0e08bc0f2874f0e1a1ff43a587090fda150c7b585a303b643643368f890426176c52785c10c06180452290a906e21624521471382b612cc346851682171c3c6878e9d040e076c2a790d91f12156c2a6810b03ce0a8414e828b1c3e3d1c77b80e10e170bfc13b467180660634084410b8e1e343c7ac83af21b2153c2a18f6b06ba3e242ad87530e261e4c1b783e507c2117c23986711b3e3e0c70f804b0066063c875810a8ce31c3c6878f59075e3a74103854f0a863dac1ae90d91f12156c7b2857d0e161c24338470b83b61d2c3c687f503ce0dbc303859a8ce31c3c6878f65007a3d641d7854f0a863dac1ae8797213519b633886e30cd9153e00f8e9c8a87021c2a7854b0a860d641ad835f1eb23d947be85731f0e0f5c25d84071f06)) (q (ReplayFast.packedGroup 6 0x2d639e87390e661c5405a8132a48315c4313523f8486173291ec055027548ee2d68226a47303dc0df816ca46f071420d91e8a46b19d434f523382761cd43b647318ee61cc2918c77702d948be0178072a45b051c0828196a457099486b522984ca0be2913c4e703964882912c0e104e1488e09384aea443149c884d1090d394436377910ca43f18ec1544a638846298a90ed139081948660098108a42f182407e8e76a41705440dd51bd8e8605ba3bbc7410eed20ae0a08677105605ba5b6c7430d392da601980a49687110c85f4a638586479a45acb6d116a2d0c12c8a63241646f45b451fd833a066c8fe80cca417106c45a51fd805e019490351c9806a45d28dfc02f21c6005a5abcfc51c5a11cc7cc4b4d80620dea300c1d70e021802593c581073525560e280f923fa456a45ad1bf116a2d0c59380a112a92c9e59388b5237e074c0684ac7829a13fc0cd49e581c2043a45acb43116a2556563825316d922d65b691bf2416027c45a8b4313ca2c9c12c8a6323922da40eb87010a6e443c283806f16ae0dec0868b4d12aa0dac07c8e36a3932d0c37d920b13ca4864276838d20324722905d1bf1686279490c8b2716da1bec06881d716d213b41c68b432416485a90dc1d70e0214e25b8c54b0aaa18aa45ac9e5164e22d45b8921b158e0cd42df85cd1f71486e4f28b71243627945b88b6d16861bc490c91bf164e22d42dd8fb9242e47a45b481d7048a034290bcb4324321fac3c4921706ad486e1968b42a433070c5a15217968609648e38a62a42b1f3c3f152138faa1f82908c54b21f9483e3a08786a41b476c1b751ad8e0246b28f6c1f304d6005a8cdc62f028e42940ca4b27a37e10bc59350e98e02466a0a4c147029218ba593cb6d237e2da437c8b4303a209641298a63158e47b44f281d30142032c87491c7009a0e344aa87e30e6604ec08b81eb164d47b65b68b4304a62b1c12c8a6316d2074437c84ed071a1fac3c4920ca39302248f691c8a41b2d0c5b68b690df2471c3c5920b862a4722904c09d21fd47860a091e0a40f051c0a48016a1d322d48745205829e06ea874c4cf09a643a28f0c32123c1480e08b813aa403051c0828198a3ff14ac8fed17d027947ee37186e50d9547e638086810d9547de32286e6a3eb17d437351f38b3647c684c874ca1d343a40cd51ef8cfe13f436550a98c9a42a28f6c141062a05ba8f5c245015547a627786ef0719478633b82faa3bf15d41bf518d83a21bf4295518b8d3e2d963ff878096671e1c3be84b68f531ea43f248b5a31647840ea8b6d231a0c3c8ef88b516861bec1298ac706820cec0508b711666032c2dd867712aa471c02681c910061e0c3c087330ffe1a7c26784df16ca05340dd8197022a03c409951dfa3be2db28f0cb6d23162da420d91e9068247828f4cb7116d22db42758b4303a21be48c6830f071a1fac3c491c71005479e0e7805523cb14ac8be813aa3c700d41bd51e1958e094c5a151df84ba2d0a8edc7550f29475627e8534a3170c3c8df89e523aa2da48e1870103ae46348ed8537099e443c8e3804d231625528eec069013e033a8edd1d516d210bc8df51d986ae459409d51d596da106c8ea51d780de033a8eacb6d13ca13b45a186fb03864634187838d0fd61e248e3878aa37f2db48df8b42a3a7104c29851d18d1213328e7c09f0132005a8e6c4cd0996110c28c51cb8c76047424f51c9842a2cca8e3c1eb2105471601980a6a3870d348e0c215068d46fe12e88b490571a7c3a1c743105546f6209841f082e22d45a691bb80de443a8dcc1450cf20bea8dbca6b02dd46d60a284b8a3670e442ac510da21a0e328d8c57306f146be08c813aa35b07542858536a357075429c51a9829a132a8d3c5850735469635f8496a34703e40b651a1871e103a8cfc1c5071946365b6918d14c546763c387e70a55466e285912ea3331d643c25197a1ba0e328cac0810159464e0b790190719464633f84caa31f075c29a518d84b22d0a8c5c1bf0a0e13f45ab8b6501f2050c09e816d0e761cc28c4c43122db075c29c51658e6a1e1a897c1d50a69448e21b84b6a24342743c851158cea12da886c69f22131ffc3f050f3823204da874c14d16c9438e02081baa1830044038509b8fe6151a84bc38f095d415e37784ef0a4d1de63bc87eaa06303b42fd827699871ffc3514a6b8112033a367c0330d9d20ce01990e8906315c4884482f8abe425a3e0c2970f8105ae0e2816a905b45ac7fb475d8aca1d72411c56d21c520861688cc2903b43cc818481b849645b240ac51d22c920361f59122900f008489742cf859e29aa401c34f22291fde0ed91208fd30d9488647dd86b6426a3ebc02721811c5e0ed87168e3700a438d45298dfe1fda0f0c1db03c10f461ae83d0871b146c294438786b60e1a1a9c35b07190aae1a982aa854f0d4c15342a586a60a9217bc35105ed079e0ed81e683c7076c0f141e983b607a2134c1dd04d11e2e1a7905686af0d3c1ab443d86be10f21c4c35b07110e2e1ad838a88730d7c21c444186be110221dc35f087512e628e84b88f131e2c3c447798f161de23b7c78b0edd1d5e3c587568e6f1e2c39b41b38fd206ca3a0c7e90e811df63f487d68e6b1fa439a40098efa00223aac77d0ea91c7e3be871e8e231f7438847db8fba1f6a3dbc7dd0f6d1c8e3ee87228f87) (q (ReplayFast.packedGroup 6 0xf5c1f58e86825704ac39387bb1e4104ae40485e50c22194c32b8ee10c261a3c69180d9218604040ae812b1d161d8c133826905561da43b982fa9a470a7c870816110121cac86140098ab6348c2a68009053e0a6413a935304ed4d762be83a9007a0e2a9a9c2ad05fe3a5241dc43d09320e6c76240098ab6348c06c854b06be3c843e2872d218604045a38051107602340044f218bca036421f84b307ae3b841f58ec89a4703641af81db0542081c6914d558752403a6a3c5e501b235547908d81040e079c3a587530ea21eec39587f3087e430c30984b302b61a342718d46a6030ab40fc4f2185420a6413a82ad1aed35566aa828d054235d26aac20d0bca377c6c08d9126a6079c9a187530ea212cc39587f32186184c3ae815b0d1a351e28b8dda9a2b34546f04d3f8afa0ea42cd4d159a2a413a691d30103cd34562a6854b0032003c0068f211a02345487a874b0f76348c683934309660f5c1f58d3e9a47036468090f50ea61cac08181631aaa0584691823b02b62af413b83f7011e0cf46a388ad085e146268ac2891a0e0a5413a82ad1a293c861fb8ee304760fac8178019040e156c0f287530e3a1d2c2a685491e420ea48109359880e4042790c7bb01b2081c0ed8019001e002c1af843515e64d6401e90110736101c24c90bf087a17a410a82791e414d669ac8706a6b70ab413a5359811601723eec3a90fb94d5e2dd8be6a6031d4c3958101168e014498053559cda413406c855b003217948258edf1bba076c11d82a126a61f5c21f87530ea212cc39587f32186184c3ae815b0d1a145c822535385424d460ed87c50f761d5440287d70b7e184a9a7d11f21e912c632684b0a69b00ac0f44cc7804a007c663534b802a02b28a8c4bb22a11c6e134871b0642184a9a4c6f706ae4d1e40c865aa68b0054054534381b617a421f53418d7a4cfe2b8862ca67b0c5c55c52d58ae24b5240cc78910314cee2a585550c494ce600880a8a5ef00b497b5337801e005405350e188d6179487053358cae1842999c23b03c94cbe2be932ea663017489e8598a65f0e94996c5e10b314cae2be8598a65317bc89f5327831a02b2992cb7305a22f0a3a3c79f0e8d4c8e0468706a6430b441718acaa63f15442e7531d8aa2171a95dc5710c4a15542e350afa15e04da529d2bb14a54c6e32b88b4a63315c42e3531786aa08ac19c53158bde038c241913ea627002c009810ea6231d3484c91328b6b16d43f6530fa41a079a986c57d07521d3484c90daa6174bf421e5309803e0a2c38b5307801e0e02982d09d0f3947ce2b191f30e2d4c0e2b6828b03cd4c063a587530e0e1cac0468102a5ff1d2c85087dca5fb1f0c3a952fb8e221d4a97cc5a721f94bde03992f58022029a979d20d03d10e1e2be8386a5e312ec87e52ef808a0e6a975c57525d54bb63b68735026d18363a887f30c194bae242905ea5d3179c01381e90e961d8406b82670ea21fcc23587f70c2618443758820a5cf03b42fd8278a5cb169c2e352e380620df2873d0e70b814b8657782c915ad4b7e2ed88b2a5bb17c41394b35862a2cd296dc18f02194b6600a810e8e431c843a752d7831e417296ac5ef0d7a18b2969c57325794b464ec89d7062e279a1a9c3a90afa00f41a952cf8aea458a966c027020242e40f35133874215f489952cb805e4b2624192c781c6043a962cb1d12960b2459b52c383d21844960c7f30ea14afe2ba92bd80620e0295dd2bb058e0b344a452bb92320b2452b52b9864e200a95bd2b7166e0c5c59552b7863a0c9c5c852b58ece1dfa8edd1db03c947d62fc91f4a56719dc34f52b19c363dec1508e9aa55f085c00b52ad804e0782955c08f038205ba954c575216d4a9e10c81ef0ab14a9629a86e3095d4a8e2d485c6a367103420783d323654a8631b8119093d1c3638681e6a53f055c34484c8a53b1bfc30f866aa4431bbc910529b8e0619aa94cc509252f1c0c89752958cee0be238ac1c10fbe1f9438a872502ba0302949c1cf084614aa948c63b023a0aaa947c4ef02dd4a3608c8637093920ae27b882aa5171d543a4482b864220aa676cced041a07fc7504ced9a26080467646db8fc61f9440988010cbe1b6c2f152898a564a1c3b7c76f0fd5436603f90d8a4ff01fc056510ba4fe442c588525d85a24972943c2d1022e18e41554d85846a08bc6c25285846a08bc6bb52839b4a08b475152819dd608b46f4527fa21616fc618527d82820c8433b9248a4f71644410527982ca059c6b549cb93962c3c26b89d29397135427789caa4ef163c559507fa0fe08bc1168dde8963049c25852758cea4432939c1cb027549c631b865aa4bb045c92e5023828e06527edd12b101a3f6c1fe9022a4df03ac07381baa4db407c6ef83e51fe949ae2c983b6946b13ac27684d3146949a61df803100e9499e4a185bb127d49962df85bd133d498e22184a8a0b341647f85261877e2d3292fc4eb09da1394513525d8dea47960e591e4a4b7002c00880aca4af072492b525983aa14242995257864e1bc416a8356a4ab052c0dd525380aa480a90fc11d243d49461dd8212a49f060c852524da44a418a925c7730f0149263b882faa36b19e48da524782964502922c5f10c55490e0a184dd22311fa63f481ed03de0e6c2084745888612b205ac14106a2070405a8169016602dc3a287330265) (ReplayFast.packedGroup 6 0x15bc9a6470b8be21c2a668c6bd0a2931062f28267218520ee0e586f50a4e1fde8ae865e8fdb04640e586ef0f8745fc29347498a9a4c1a388c549263d1c262b991848a8f0efc97145178be209da25acb650d3509a617f834284cf45dc30941dda16e032a0d9c1d10dfa19d426a83272572057e5b2869c82bb091c055412b8096469a046c20d21b500fe0188cf9011a151c09581dd0f8600fc15085e508be00c400690f50e961eec21f84b307ae0fac69d403f803207742a3856d0256117c3e187230542076c2f2803106be099c3eb87f70e961d4c3a887bb0e561fcc21f843d2186184c308851d0232057c0ae81630dd619d431b869f104a20a43e7877d093e12e403d8711007e31040d9426784ce00640ee85470ada04ac22f87c30e460234018800d0452089c17f8d1c84cf07742a3856d02561f0c150808d0bca0014018800d04ce08a411d845f1a06089c17982690ec22014309868d0b9e353a133c0190ada117c15081db0bca00c43eb87f70e961d4c3a887610f761cac3f9843d2186184408c815f1a06099c168813b0e5e1d9c94841dd806e00c40ee408d806200dc04681dd81b23382046c12b0a8e16bc2aa85e506e6117c01880370032003c005808d19a6337c0ed856d00f612d43a5851703b912d62a885a106be1eec3f68707087a12641c2883a83bb43d42d48ce6811b12d42a3856d0256023414681dd0b42179422f801906be08b43eb87f70e961d4c3a887610f761fb439587f304ce10f486186130c220b4466c815f0dd615f485a408d8e1212d42b68031011a33442d085e508be0d7c3e28749087a33642be85a91aad33661b9800b0aa212641cd80311a6d1c2625a8031011a33443aa870899a3076c2d48cfe811b00c404681db19f102362b285a10bca0d7c668808d0fd9334600c85651a461554018800f0e96332c675870b19dd332e11d87d6811b00642d785510bca0dcc22f803100160d7c3dd843d09320e6c0468ccb0e0d023603d8cf3054202346604ccb870a0fac6994cc999920a2c1468cd2999333541508cea8e4708dc3914cc1a17643d241dc39b19b9202617f82ad04e104ae09587c28fbb4c1421c47c3806200dc67047138d861d8a095c12b0e26151a394c29f02c2430a389c4b508d61794002801903b60a842b6871321861ca4395875110121f5c30982290d1a16a42e747138e2600c40b18d4a8ec716a412185ce8e27076c00c87130e111d762d485ca8e2715b4150846b0bca036438947278aa607e2391c29b02c242ec0f4412b806200640068547025612d60188cf8825715b4150846b0bca036409584b51aa61c8c389c74b0ea61d443dd872b0fe610fc86187130c251c8e0ed8709845a1f5a25ac2a108d6179406c816321861c9c3dd843f096612d469e85b78b5e0f5a095c56d054211ac095454780623542002c035006200dc00c800f001a002c2ba857306ea0ddc004854708d63544005800d001e00642a3846b000a37822c5c34104910016005800d001e00642a3846b1dc6002c006800f0032151c002846b209d0016005800d001e00642a3846b209a081c2ad823b03ca1d2c3a990a10e3a1c8c235858b26ba02dc2db80fb01fa016c00280948b6f02dc9ac80cf25bd162e1f590208a8f39b4670854d0a96156c2a48d6b0b16151c2ad8df90b6e3942347c50f029a14622dbc207047607943a590a126ba39241fb84071cb5151e73e8dfd1caa1794103854707ae1d2c3a984b321421eec38e935d1c960e6c20384991cbe11041d880b9000e01722c5c3eb1cdd151e10385b72612384a004c54b0ab6152400c800f001a002c1af843526aa00242a3858b1ae2356c6b981db0bca1a3c3a5875121421eec3f988231abe1c246b285a30fda15f46b1839b0932194c6ae854d001e0bfc85f82788e130f5c259843926ba12641cd8d628d1f081c2a6854f2612357c3858d5c8b17162c7374653840e179406d930b261116de0f282370e1638c22c5c54d0a96156c2a4858b1bf20fdc103823b03ca1d2c85085b71cc20fac72b840726ba39322dbc207047607943a690990e96076c1af85e50ca60fac2db84351c8a0e6c85f82748ca71794103823b03ca1d2c3dd90a107ae12cc21f8439000e12641cd87dd1c91162e2a5855b0b161d2c32982072665194e1fb8df71bd60fac6fa83d7080e12cc6f993430afa0ea401e87bd0f320e2a2c5c54b0b1516de2be83a90fda16cc2cc458b9c1a1eec9a183eb09660f5c72845478a9a152c6738cd319d233042f2854721ea1d2c3a887bb0fe6208c66c870b19aa4d0c25983d707d6337a2a3c54d0a2f0a2c14b8cd526b6335a004c54b0ab6152400c800f001a002c68a800919f2179406c835f03b60a8428b8cd10b1610f421f849909660e6c1eb8cc9199615f42d184b50a8e333c3f987290c26430c34687088b170a840ed87c5213a1eec3aa88050e2e1f5c30986110b1616dc2a345179a9e0a84095c5e501b243d43a587530ea21eec39587f3087e430c309875d0966056c34685171a9500262f280d90a9a152c2ad8d47001204ac150820703ce1d2c3a987510f761cac3f9843f2186184c259815b02c61a341eb8517208e0fac80d412b8bca03642a5855b0a920d7c770865303ba0a34095872b0f86430c41d803d011a1c42329c3f70a963a2432987bd0f320fac743840726ba3a12329c43f0966)))) (q (q (ReplayFast.packedGroup 6 0x485e5308ab1136e485c54a54059786094c60053efa82250149f7541184a60954a0688b9058a22a2a07c25304aa2322a06c25304aa2342a05c14f0c5d5026841810aa7ff064c1a64ec79d8e094c9ff54078dee3a129f5d3eb155d5016a028251057e22f2a02cbdd058a2de2a01d07b1ef2176c7bb540185aa29829ffca67123a0b0c52b53eb85c62a128ecc04703f13b1e4938a85059229a267fceeb19fe0ebc7604e85839247626f9cec71be60a347424ecba7d6094c12a88c69b0f02040544d7b806201ca40dcec11b0e0f947654235846a35ea126c24d1036094c12a887aa72b4e5476083f11b0d4ff667c8ecf075a3af29fdd3fb04a6093c53d53fb951e092c5e053f98b7e300a9e7c047279d42c631c90b124a54fde6648d00a56b1bdc0e492b4a7eb0d5c40c865ea7e72f249c68c0ea7e3181c07d8e709beb18146fa50699a9a41a4695434b82ae05341a553ef96824fb612888b2a7d7236c1288bc0a7d32d9c51b8c0f242e30c29f1c1cb27c5298e08b8a62a7c718e408b86f527c50936126881b110d4f8e29587e3206f1ccc3b5881327c540d681a85db206d4f8e8038137051a196a38cc71900b94dee9f1937aa7cf40ac2ed902ca7cb10bc88753e38bc2177473c537b9cbe176c72e4f1d9e3a4dea9f0c6eb0c0a196a9efc00d002201d29eec6f527b7072c29553d9885a034a9ebc1eb05d54f5676b82811d114f4e16a8a40a7a3201c08640a5806602929e7c2b103f12bee2dd8afaa78f4f3c2ee93c6a79f3bac2f08ed4a79b01f40bd80aca7972b8c12c8a42a7933b842ed8edea78f176c76953c599f23af41d18ec4a56b4a1c95a8356a7870b2c49747a98f5214aa678c01d19e14eb637a93aca78307248ce53bf84b224ca9dec19102194eee07b93b9a2fe14aa9dbc93304ba211a9c6c1d1233945c69c6888ca1bb45c486e878aa33b1bf48ce878aa76b195c82753b384ba22829d8c187015502960c68109002a02929d7c25d11454eb63fb852aa7572ae416e8932a75303ec4e353a78c72197a126c251049a2a129d2d3a51126096443a53a584b6097452053a3a2ba14aa400c5bb14a11f962dd8af08bc71f9440085e2a73f4e7c9d182d705aa26729d1c8b527430b8c4a9539f97ba2d0416e8976a73b2a1455782e3124d4e6e1938b18a67b18148274ae1a67a4e6c193831115c14e6e56d831d15e14e6657788b505aa25026d5cdab07c636a29cbc0a9015a3ae60e980d29afb35f475c83eb1af535f61fe83e31af94e561f783f71af54e4e1f28db2a72301fc054538f836a032a9c6c25d15714cf6564933d156d4e2e0629389805a02a29c3c1d303294e1652685bf15614e069c0825315120cc452b538394a228f41938a40a7034e04198832b16814e065b7832317bd4dfe9bf82330462361a9bfcd79046a3ad29a7c253136d4cd60e980caa61b095c5764c4188d63102660c025198147fe012934ea20b072c8ff45578aae4412940c55f2669182e2b2860aa1c30a7c8704723804a1c8a046c55d011949d62b3930c89ab135493a4d859b0a4a02947c1c5251d489e3779226a4a7071c929521789ea485a8f3c42323cd4d7e26b935ea34f158c8d35333804a4cca996c5612659332e0ed8cca8e53008c39452d58dea20828f4c47b25a9354e00f8d52998f00ac6634ac783aa2b1a8b7c1c523d1201e380916e86b30d6440347d783b61f5a3c5c6fd0f154df60da80d0a68711ac9a1537b99da07f41058cfca6f312ec1eb5377a14a04428fec1d323f945de2b0802b22ed488e3269222a00f18e41544fd5802a003c0638189014d3f460ea85329e7f06e40db81969e53105420c841711e93c76026820919d934e669c80bd0176333269ccd41016e374a69acd351c1a0a0c6fc4d3585360a147454d2d83a606ea694c25504ba2b8a692cd251a523c741d48d389a53349469a8d29074a34b2692cd251e3a3ca469c4d259a6a3492794cf1d07623f4269ccd391fcd3c761d68fd49c17382c14482a11e51382e730828b1c15393678e828b0512393278ece0705423c7273dce7b1e7e0a847084e7b85160a2473d4fd5875e0e8c8034d3987620e9c7ea4d359a7235141d08d349a730eac1cf8d38a6eb47d413b537386c616140575371838607340e488429f5b07440e4899a9f2b3e541fc83e31f593e567cd83e71f29308e28d851f18454dbe48980fb14494db62748e6aa6d74dac9b68b3901ee25ba9b6c0fd01f225229b5c90513b203ec501536986220c544f053678b5e021c28283d68983021426083d6a6cb01fc11353638dfe199a889c4d322254d8609f82faa6bf050c9aa5359838a05b29aac1c502dd4d4e37a9270a69b14340cb5343804e0a84620532d874245e298fc24501514c3e2f7845ca61717c49ad53098be2189a85dc0272176079a983c54d001e0dfa3cfd35d0f3e1d4a96fc57520bd18462ca8610a34f081c0f35177840a079a8bac21303f145961089146a1eb15542a685cea1db00ac98750df8e3e1e8286dc2ad04e5430e2b990b69e43158c100932c9d0f0b5472bc1371c8b45941ab460b8d26182a6fac607182d35ce00a81089ac71d546ab4d5f81c204226abc0250ac608b486f4d538ac643b26a3c56303c934f62d482269a6717c424493409a47010c03a4d15806e45d2679c56319cf00940f44cdf8be2337607082768ec715c435f876299b3) (q (ReplayFast.packedGroup 6 0x384a9fac6f727e954ce265844b0a3154c62be808c9e674f24a6482891e6554bea87951c9a6f54bca9883b1074a34daa98cd4d074e4032a97cd41200a0ea481553e7a7ce17842ee904aaa5b13b42698a32aa5707440e281cb1209505ea0b8edeaa533fdc1458f10aa4f3f047cc83af1a393cce79885db1e6554966a08fe3075e40aaa91c1311cb554860e980a10195534e37c94d2aa3f06dc065551d97be282c1908b989e9f3d3c70b828d1de1546e4a48905066625eaa38d47101fa2632a8ccec519f20ea476f49ff86220c9419389feaa2f06dc069490f8392070c0e8890eaa2b25d40df8a089caf046472b551385c60b5c4a55511864a539c0b9d20f02e505a60e1832529ce483c0b449fd864a0c444fe550faa1e278c18a8b30aa1f0c9418889faaa1b01f40dd54b580fa52d2a85c1750159542648780fd12a1541e0da80d2aa0b038c084550385ba295aa80c3af199953fe32b9048a9fb06dc06854e385c6538aa7dd087256553e6274947ca7b301bc9ec519389da464aa7bc1190c6e53d616e94c0a15f18dc08c90af0cbd53ce3019482a50b03e452d5283a50a4a0a0b5c4ed02d553c60378212a06f045c31c9036a9df13a4a6947f7a90218dc3fb47c38dde1f0aa76c033015953ae173866aa9d30b54a4754e783860c941ab45cf8d7a173aa47c4e7291d50ae16b942aa68f03dc45a513783921bdc95c84f1064e4d1c3c086d70ffe44daa72c0f7064a50460df941106ad538e07c81c9065a13d440194118f061e1c39987412821520e08b8639290527064e089bd062a2ada4e0c32506222702a6bc6ef01ee535a9a3c2e324ae18149a34445888a12b2a70c0b728f5537e0868e1ea9bb06e408954db81f20dac71d511982820c6c88c54d9821a38b23e1c1cb01f6139c3e15473a8e604daa6bc4ef29a545768ae865ca9ab40c485f54d3837e149c3f187e10e661ceca08d411026d53463038e26a99f17fc249517da2fa04d29c9cfaf27263e7aa66c2d51cad532e19989c2a99339bc2ed8e6ca98f176c7fa54c58b1e0dac71f51bb886246eaa61cf871eb20ff46cf4e578392395aa60c0fb0c0e520aa5fc2bf22614eee08b81cb05864eea72bc0f7064a395aa5ecf870bb63e12a5dc2c3157152e657182c915990d9e1b3836309514b8699092e0a96f0d9c2fd8558a96b05f405653a785964e9aa59c02d00e94f2e9e58af6a9630a7c771517f851a3a2a8adc1cb01f245fc8ad50f7a1ee3e12a57c679028a12daa56c58f0b2a2932a55d167125a24dc07e88fe8cc317bc315465d8cc21b4c32e54a98d8218a2a53c559088a42faa52c2d32571528e36b9136a9430b5445a549f87fe36eaa30c4af28c212a2a4ed02b1fc60e84802549b81f626baa4cc1cb022e51f23a1c74302d9525e08c8e84a92b182445a54938cee0bdaa3bc8130ffe51da9e0c2e3278151de3029476a9231dac154548f864e4372a46c6ef23c9330e3759257064e1814661548b8cae40aa7b1cf771ec60e847aa53aba7560b8c16b892ca91307fc76f54878f061f2423b51978dfa0724275919724ad521607c8170a35314148d45483a15e196a986c0f72619520637a852aa8ff023c4e2547da2fe1492a2cc0f705ba1bd4a2c93b8a44319dc0e586ef09d6441429591e524421f7c0d39186a8f703dc199916f09de1f8c3f087330e7604d40d39358a8f307fc6fd530d86664c32a3ace4d1be60ea40d0411d823a12729fbd47527ee278aa3ac0f701f22d529fbc0fb14454ea69d485e11bf608b46b753a99ace08b46fb5167a2ce4ea44de516781ee03e455e4e89a2ce0e324f7ca2127c627ba73dce0b0bc2393673d8e4d28ea3bb2705ce0b1dae37dc1468e88a1bf00f41a990df00b906860d093f6a8ef1a6c36b865aa8eb0a341508e8ea8e71cd440b93a68bc710842f14d0599fa0a2c682547181ee4dbaa37c1b5099151b64bb825110b551ae21b849ca8d3045c7424231845608c46c0546789de0cb486e54658a0e125a2f1c1cb0bc5518e87485cca8c3048422d545f9c7639241d08e6ca8bb03ec882545b8b1e40aaa2cc1a702d535166a2820d040233d2a2bc117200d351676981ff1a895156191938ca8a71bf48cb878aa5131bd40e59288a8a31be4295544f822e04daa26c6f90a45393673d8dfa9be739346f9544ba136184aa0cd4190e5d512627e84caa88f2ad419289bea2630c949c65069a26241a2a10c58f2841511621683c8a88733d475d83af1da51c364c1825312d9016e386805aa8834294094543f860e06eaa1ec42f22d950ee31c82d10cbd178e37c85e30a5550e62758b02a86f4f5c10954359a9a176c6a754338dfa4792722c1c901ee0c947228138a86303a40dd4cc399861e02a17c1170df24792a16c2d505922ad2837d06f1b4a36641f18d9aa8570c9486e542982ae053c22d4d559a9e35548255427803e354c1d4803d0e1d50966f293bd1ae1165e2be8596a847108444e54218de62082a0fc01300e550767fa83a1201d506e19f86caa1cf439c3a75091a1220302a0cc7670555505e73682891e6150560e19413865a200a8ded04b1bba0ff47f94ce9828646f491a4cc981ee04ca0d0ccc919d20a24683413d827a33920b8c171034205ca0d1c02703c904f61448d04827304f40d18138a823069c0b653a581da123a986c4ef22de40640b9424d849a4e94526930d113d) (ReplayFast.packedGroup 6 0x490ab13c5ed0bd61b9ab12c67509b61a62b11c2bf04ca1e2c884d24b05ed1a1618680ef0d121a1422a45238dde139c30486772212148ab10c0f9026e434c24e561f8c7e18f42ac55778b8655dab0ec4332439586e7be8f8908ce3d62b0cc5070a61585e3208666a47b071c91e54618cfe19ec37293630c3e1874a308395015d585630f936287ab0f5420856138dfe1b12b08c42b2341356e6ad828d1ae9583e0e993870d86065ab06c61726c5018632084ae80bf0184000805e9c8b0b54722560b8e0610ac2985601ac022a2ab04c5810dcd2e9e95b8ba6ac0f1c0c29a56058086005a444ca8711120974557530f892e4c3c2475603863a0c9c5c94ba7978a0c445d350b9804e079c85c80fea2e345c4562540f8bde115244bc897281e3b2e12e825115fd225e44b88c89a533b2c44a8d2915ed41f647b8251162d2b7683e9603157a0c4456e560386460c4c596507d95ca41f459c489791c6094c44b465f8b1e197aa07cae5281e2f22577caef281a2f729f6d3ed1682095445453ed84a64fb2b00ca970b1e2a52affc03706f5057e19386f102be495aafec50d0d995356a6a90d4abf71b843728666abf31c0c29c55f78ade11a406c92ccabeb2d5459c825d11594bee97d81e0a66300f42ed855d041a15f41d49330abe741341d49010abe31a3c9c38518abdf15cc2e355ed93562a241908a6cabd71be43778bde9ecf11cc66c4f6397fe2efc1968a169ea33d8c7a88f5d073e3d9a9a1c56d268543862b290e08acf15bc2b3517b831e45eaa8ac5b12a29554e37a9552ab03071cac044458c8a1112a38c6f328e1512633f9448a8af0b44a2b51a7803e469a999c569266557a63819188a35319fc8d45247867e491a974c28d25d13fa67f48dcf9b9e0fbc1fb83dd1b6d579eaf38d9d9b3a0fbc1fb8d989b3b36741fe8f54abcf3de47af83f11b4957967f88ddb07ca406a29bc1d70a6d45f60e5917cabc703141e055e1801e004c03a4fdf818a09226e7cdcf07be0fc47ef4dcf9b820f646e755df951e106c54655dd9fc6576e1fd8dd2abb33f041d58f98abaf374c80983e51fc5575620b8aa8aba715cc97155d1837213226e3c3e11b8d573e27084ed1815131604284c502b157367558d78a5e700ac97955cb85c2266aae4c1d7085e0332ae3d5b715091c3e2b183a9007a1c3aae2ca41122e0b8c52755c3822e53e60e280f929f157061fb83dd1b9156fe7ba8d0f07623e12a3ec1cb28f956f6520938d149548362ca859318293aae75383e51d55336666c856f0056483282ac56b1dd9387670c8e2708ce3872775c56320a9159e2b385611dd556ee2b185690ade3ffa7c0d5bb08e611a47c055bb9ec211ac7ab46138bce184a8bdc03308fa45ea9a5c00f269556e62f28612ab6f29d418a89b6ab6b2a0c4da831514e556ce7aa8d0d075e3dda68bd5b31a42345c1d58d1aab6756cc1d883af1f2d56ce7ce83ad1f6d56c62ae85671fe556be6fc81311d391c3e00f870f03cd56b67fa904f08ce40f2ab7c5fb2add336e0138cdaaa2b159c801490f921e5452ad2d2e1126554aead2841b082e2efa9e1d2e1278625027a8cf6307560e947a8548385a2520aa8ad52b2a2956ae9378456ab5307440e48980ab4f07240e189069ccb39942338e3ca6db03e49b655a5978210545eb42fb8dae0beaa7fd4ff2089568e7e286571f8156860768492a2df19d40a184e3096d1d0e3a1869e8ef345bc3bc91e0aa671d1428a53a382a254ca9a9c5712611490e18d90d70eee490a8c9c6f527464d4a803d007034e0be2895c5010d893f6e0e79192901b44ac7ed880d07fe0fec7ef559f89fe44ba959c7ff2565464e0479192ab3b4dac70f559b864a38b2accc8d3066622a2986c1cb2619538681884b0a61b5384986559780aa04e2abcc3272af1468e27a91a2ab2b10d485f55938b764acaa7dd4fb23c156460db8534ab1f141c364558d86360c7450755538dee554aac5c02d014d544607b9510ab1304649118b3a9cc710dc73155878562084a0b9c1bf01ee0ccc27b817324ad49c62f085dd20a9206630286eb039a0b5c95c881924e156161c184b0a947528c9f0558385363982ac0c1c9037e219aabfcf752917522c8175481839e5202abece171de20a2474a557b808655a28cec1d1064e4672abcc31d173155de2e28558aaeb1ffc34c5091a1220e323fbc6f50fed55ce99b8542aae30e3c911555daaba25b2ab7c0ed08b555b627e86c4aad755acab688d105ba213aab6c2d505ae2172ab5c8b511520b8c4245569805a01ca439c873064e0cb4432487390e60c9445b5567836a14daab2c1c3064a4fd2ab1cfe3205a0f8c809556181c61232aafd03119be123aaaec2dd166d556e6e283a91bb9548e6a095231ee94b562f092d4a5eb002c97a5559a3e2078a3f7c3a126551a4634887eeaaaf0e846f955559bf200946b555538dd62f6aaa8cf651f0a0e847ac554f861e3a12aa6c31b17213cde7398ee505123cdaa05c1532815552e0eb842f01a155267a685db1e9549f693e877eaa8f1bec1ab47a98f520edaaa2c6f706ad550e6d78fab07ca3e62152c1170549550607b8e2ca0a716ec829553f9f72176c7db553d87ca390226ac5bb09a954cea9984ccaa7716ec88655399bfa0a34748553789da534aa87d50f16822e6418d8a0aa8e31bd437b8bd6a6df51c49b755358516))) (q (ReplayFast.packedGroup 6 0x425a95ec3c1257a0f1ab2bc0cd196e0fb41fa8c9918aa15d48c156198aea4d5e9ab9618ac8f221420f8aa8ac33326c1f78cbeaacf104c20651a389ea2db48d1535787da0fcc64f48d7a6ae104c207838f11ad51262ba837899130d942b88c88a6af0334209840d081e0d941e9839725f24bf6b138558a5f303342ba8c99019a15c4b2352f38bb232e28e8c1b70a65469e1cb840ea3174d5c5f54c278a3e23bc20f8c26a243054400b50e1ac8a32da6b9c00d1ae542c6b238c9898b70b44858452f8a3e147462d8c1b08262f3c20b841f17da23a40eb852f0a65316e2098c5aa167462c1ab4c63a41e0d5a297c51f0a3a306c297841f11d209649ec8a9a98b7147c28e8bcf22da23a412e8c1a960f1c04b0c40cd819a32e246bcb07082614748b68c5b11ae2fd262dc419082e23ca46bc41f11ad315e97180ce960f146c28e87b30826597420748cb82ae4742402c70109fa559ca2446838d061a1c2ac45c180b217023fdc03706fd170617285c08f6b15ac89047b397e61c5e20b8c288c231d549994085810a0f5a2e0c6dd034a06c436a90b288530fcc1fb8381006a315a066c0cd07de32643fd87170b8210a41ce83b10c2110a606685d90b8232f428d83dd195e32a48c28c6908d659443de87bb0f66201421490e107ee02c46458c5503261d0e01a8081014d1c5e06683ef0b8232641f983f7196e315423c905e86c30e1c61e40cd8e2e1ed465d80cd06c2472462a4361997a17041b0918508f2117c3a18c5518d232bc85b965107761f1497e8c4286c31704209836125c621b61dd840e8ca71c0c298436186c2170465e8413196e31546218035216e0f1c32983db19524be4040844b0726005a329c45f0a3e124465796510f8a1d5463b8653234e31f414e80e10ce2322a066c7170f6a03342e08cbd00624b8c1c083bb08be0fd465b84790e87328c62d8cae819b1ed42e080cd230a0fd465b40cd8f6a32f41fa80cd08be310c65b8c7718d211e462892f3195d033638b87b51976318c1fa80890b820e048d880cd0e8602e462147438a3e146c1c78c072b922382066c413188602e46218cb70112147c28d838f0e8623ac066899103a628ac04980f9160e31748ee820715391d0e28e851f2b92232c474851f09fe13f443688ef0db206b40d286d50a3e0cb442a80f90e8559162388c689913169c2ac4c638b8232f420983c706fa0de43fe800d0032117c631964507ea3222b22c03f260b59443e292fd98ee1d546284c8981123222631c51f186e317463182070172437a644cc89189a31d463c83df2c8a31ca979d2fd2ca1316e1c393052ca1314e1fa8c5a8f6b1c5c64c8cbb197a157cb2f83d919520fc41f68c550102596497984730abe0f6465480812cb2169c65b92f118a6595c63a8033031e0a7405380b10f694bce12382292cc231e49798c8cacc3169c11492f118a631d4979c29d25e559662af851b08ce4484b288019005600a43de8c7918ba1ecc0c785e12cb2029ab2fc5c107b2172c2d38ca8acbb147428f851b071e3062b2cc0b10851594e2a885ca8e2f17041ce83ab07623264308d2e31885170665e87170ae6170465d8611197158de38085308c230ec41ce86112c6e32bc23c87faac6f2d3462146118ab600142f2839d06f6117c63b96510ff61f143dd84870eaa20143088c688ff70fcc65b4611804e18422e0c717197a170465c47b98e06585a2e0c55b0a9658dc2e096528f6f0e1c65145c18bb200d463b8201045e59643dc87b30f6e1d543fd87f903c6167c79086050a821702b2cc51b08520fcc1ee80b1196e32a404090fd25e2029c2818caf09fe063c607846b18d1594e2b98cbaac6f31dc6448c54a2a313fc7e84c898a3617846ab80bb2c6d1ed628d85e1040208ac21487b503c5321e11480aa8e2f326438b83ed196d314615091a68e2f31dc65c8cbd2c9e15342a5855b005615dc89083f107b21c5c628829d0542594c629c247190e4bc46444c518e2e08a41ec855b005644842a6854b25e611cc62a91512cad1c5e2e683d90056156c28d8c510162178410084290f721ecc3db87550f1e1fe438b836f0c0e167a628c55b005644842a68c5318a2329c05587250a0a143422d4c538ab600ac890854b2cb2314cb2dc4bb0b6d596697890fd211a02aab29cc532ca6312ab2bcc6525e2319ab29d65318a159562368cb6a2a3117c2368cb7195e4544654565388fa4542890c46706de4484b28c51d0a3e179421c564f99320eac65c46118542184438b564d818606eab25c081002d592603f8016ac8f0fbc65d56458b4e4de2b21d3052c795906040840c870f147c1c3563fa24258f628e851f01b210eab1dc0e3002d58e601e8388ac6f10a43dac7b50e9d58d600981f104e148563d090a10eaa1fd46a985bd2655127ea289215093d58ce37c838ca8a70744a2956318c861b9a9a2c631055516de04385b69d0719043344725801e4d120d7ce8305420a2c70240c1838e03dc04781710e7a1cfc3998725026606bc0604dc59b7637141d08ddca8ff51fc446809310c951fe04780911379364e048947e9b07360c1458d92a4770c1491d4e839be20a34741562fa3ea09ca3bbc14123c21ddc95552c38ada4b0a918c14124624782b16ce751c820f8472a54958c0652522fbc241015517ce2fb85f30dcd58ae15090baac5315cc1be524384ca) (q (ReplayFast.packedGroup 6 0x7547e891512a96025c0be90e32162103a88bc1d5013a0342858c39b222e15441eb503d823e50c4803c643057536769038194991f2b54164893e99070da440e83f107da3792630d0a5005e043a629ce6f1fea11a481e4c2f8392073442c4c23816e4cc25fcc033264d2f5620d9632979f1bc416b88030f0651dc3c04b7f82163e247be846708d63d648c28e1e887f036423585e5087d2dde2b992e496db05440774b5b8ac6081c6a991f11a7d2a7649389b701ee2982515c2c504ca18e433b8a2b101e4f82515c7670ee2401a4cbc14d03aa13fc0cc495fa48e052c89d819900662792420c641095120463ea87cc826f03ec0e581368f67188430c85588e2f074c050819a8c4b1c0427e85308a67104c1e4802d1b9d05560aa91208a5f00b4b2544458aaa18b20d6c6bf2631033697c81ad0dc603341b384130a5e11145b640cda5f2147c066851b108214bc22284131842105c8d98bee819b14bc0d687010dc20334209862509f6103429983d3036a4c64264847f26ad18960d687010e063182297c51d0a3e146c209852f183218948d08bf28c4b14bc28e851b0e2d14be297851d0826204431291a117e918960d687010f66194422286e3019a104c54e86252c9e11fc24291d109591ece0d687b3132e257a3d9c1ad1456147428d87b2932f14743818bd52942265a4afc1ad12be28ae28e851f0a3630643818c1c92bf257c0d680cd0a3a146c61586651901257e0d6851d08261c0c61791a112bd25fe0eb853292bf105c5fb46dd8dba0b8c165895e8dbb25cc1688b76888b111436e897e931f1a745b2954492ff147c28e8c1b1023178465c48058b1e32e236ec1ad100a1c043818445019a17bc3718413081e0e3c25690bf036e14cc20684cf131e1b74a24964e8dbb03342ff86dd0db2147436a8bf717ea2fe45bf897f05a2196c65c88110bb255d24c7c555019a104c24282eb21064c6487e8d9d1905201628d84450a3a104c0d680cd0bde147c60c840f071e2fcc2aa841911e2103487e86e3082653f42564445819a17bc0d686e108261034402929f0992422c0da81b92cae104c29980cd0c36147c28d8445184a28ac5ae84f706660d1c6464805835a03342aa8805090a03343599319216120160d680cd0d6620144c7851f0a363084612854d0aaa171c611498f835a033435987030c5120160d680cd0d661534209840f071e103497280cd289242c20d6c0cd2c4e06b2214c0f716a506b620980cd179e15c454e8b5b131e06b440284290a36103c1c78be50912140c6298be3942e2d2407b8980979f104c0d68b5b16da0d941b1840896db469c2ac83d308192d6e4c781ad100a10a4066851d0a36104c6058485081e0e3cb278bf2931f06b4402851d0a36263c3d9ca9b071e1eca54ec0cd0aea593a4c7c413081a03340d696270826469c1e98365131e58642ac498f819a06b4b138413234e32220d6c8050852033428e851f0a36104c60c8841180e06b4612861b0cfe188c20683d316d906b6209840d100a146c28f81ad1842263c34688410a3a306406683d326324d5c2ba92fc9537104c207498f8a36147c209841717de235e1c8840e90ab1a0c2ac83d3099520f6956802701ae447a0d6c8050a3e146c2148c070a3a30642818a2b0a02309406684cf0bfe1b6436a8413184216ec20b841f0d322fbc47588290e8206b454e851f0a3609645e841ad835a069428f851b00de2f4419691b6900b474c46b880509f614ba402c8d70852147c6048417083e2f8c8c488e08b8316542e04429991e10a442a88d7100a263c27e883c931f104c2988428907b147428f8bcf05c6263a402cc8f0852033420988050ae220f433f84fd22da1b2a41ec85511ae1b7428e81a503621b5428f8b5b2982263a402cc8f0852235c066851d0a3e104c54d8bcf107a2014b2e83d30bd615642c0840e9537104c2148531191e10a446b851d0a3e13f460d841f082e09644748bed23762a6a8b6c6c10a6117b62f685ef211510a62148c8f90aa194422f8c618c5203324b8c157119611644b84c238b7632ea214c51f0a36235c28e8c190826033442a865108be10a4611850514561af45ae80fd021a314e0668c6d07ee0fbc62592eb18c1308e28e851b0a3e306433f88410d9610342b883d3184628ac2798c8d18a64a7c5d8831b16b9314e22f8660984719fc3658571211a17bc5b6c5592c12103a214c0cd08261b0435f840d26ae15d48c1842918a632fa4efc15712e31a24186485590aa235c28f851b1322235c42a8c230a3a146c28f8c19019a25c45158b5d01f62db4612908d262a277a5b6c51f10aa146c46b8b5d16da0c9c5e84b6d8d1a147c42a851b11ae03346118b5d01f625c4515845f16da309eb13862c96db033428f851b0aea15c461092f3193e31b46479315032232d42308cbe92e3147c28d897117a1277e28f851b0a3a306433f96310dce2e2c33182c318bd25c607c815b0a3e146c28e8c1908be1b640d681a50daa468c612867f16ba043416a8c5f0cc61b9a42ac8d70a3a069436a851f082614c48d5916d099e21544c78bcf145223a45ad808f12170b54a884855899e235c06685ff0db206b436a851f09fa309c4ef890b12e221541968b6d2555277e46b80cd0bfe1b640d681a50daa147c8d18a0502be277a8d1c5ff23460ccc1968b3aacbb19fc37356598c82) (ReplayFast.packedGroup 6 0x1af497241e7a7ce51dca1894410b1a17847f9856f00560fb41ec81e7208a40743a985a725e21e4c81d836f08ce41348bbc6bd26311636a3b93e70ca240ac7f1948b0b1a45dc01587530ea21e4c3bd836f08be4aec34686bd0d7e40a47d984f3262d5106a3b93e70ca251046e98fe3291608b466c83fb08be4aec35e9028a9833dd42f08f84a8ef3b3c2f08edea88317846ee83f11fe550c610581fd1dbd509e38193c38c8219ba991c6ff0d8e4c563729362a5fb252409392fd24262cfc0e593150fbe1f4caca84b6800b0dec0028378a62b149c37c8b40a5fb04fc0a181bb03a62762968c641095949ee4a4806f14ae2d0493d88b505e216441728f84a4f72d04af48b3f083649ec0378a57085a40ac1028ecea4f72d04af48b3f0df249ec0fa894900de013497e92d1279e106c98a5215a42a4d8a98ac6f923ca0464b2c8b3aa5fb013420983bd2b124792968cb412bd22cfc20d8f74a4f725240378a57009a2d0458d9089059a045c93d88b52bd22cfc37c8a9b23c949ee4a4806f14ae2d04379927aa4d716a412293649e2f108478b9450a42b18748884f178fc61e9c78b52138e0650f2797c7b32c2d3c5e210926a80a7014c78b887500b2211a78bc05700aa245a029ca43112a014c49a4ec39e2e3b0a796c38f085a103a3eec7dd06a53c7e00680709b27364c44a4cc188f6480a611c1bb019201da2dac01b184512fe2d584bf07ad00261fe8f1107fe00242da8e0d2bfe121c79745b587ee3c8c1df92151a050d7e24395fe80130fac1fb80091e3e3c642038f2280133a2c6608009284e11e41ad845f03b60a84665874b0ea21eec3f992131e5a03642f2835f0b6a0e1421e521386b615f479585b58aca17942da95b899830024a1384851e690d7e06c835f0046076c1508ccb19824c8c3a551ff854247fa004c009001e0dec9689212a42b4854798400987ee3c8c9e192fd0012484c1dc93151e614f862ba862ca62b008c7458f2b27c23c62004d213009a03c42d8808906f251241bd80091e554bf697e83eb07fe4c52a13c3ff1e5d4f0e97e83eb07fe4c54909802307ee3a2c7918f2b03b608ec1af80d908d63cd4a248f310772354c9e18f18a7c3076c11d8d5306be03649e1c03d12d61d2c0458706a62b3c7c8cd8f2ea5fb484c2a6837925a30fdc7988f23242b15741ce83b91e323a2c103921526b9484e68183f724c23c8a901c5ef233712ec22d508185160a741508e029c2b3854144829b1e1d385671982831c29197e31b865e9de30504190816e99d3138c67449fda9c24352222c54b08892676164920292d7081ca134835906a222c12e8a8892c741142ed9046906b096412d88d28bbb1214a5445bfa5a227fcac689f285ef169c98c42a78bba26744bc8253128208544b582a7062222d2153c99d05ee25e41298941042a25ac41a85bf0b8a16a412c892903de15640f58963116a0bac84182a704ca3bc438091f48b7f267497e85bf133a17744bc825904a624a44a081eb042a258c4b58249116a0bac8418273014227f47d6c2651de1177617b899d1f5a24a40f58963061e25e437d8253128208541a0896b116a420c489826529ce0bd60a0924b05e916fe4ce82f70bba1c044bc825904a624a44a082150b7d177617b899d0cf617744b191f512f2094c4a0821512d622d4175908304ca3bda7d6c25912f1177632386e685ef25e417b885d04ba26722dfc96b054e22d217bc5dd1226074c4bc908113360bdc209841501a644d44c2894100de092c49442f7934242044cd84eb12f2484c7d686ef071a466ca2987df0fc216fc3b887ff128208544b5867705ee1a7414088b4a4270cac18b8941042a25aa8cdd081133625e47d689a128a6443433b896b042a250412591c7125117764ce89a112f20cb4840899b09de1bbc1298941042a4c544b585dd29f509e68fa8278a103466c42e90811339466e4d0883503ae26749e1897904b2094c4948941042a085c4b58317242602848cd9520a78725e412989410482552a909c9a11226484c8f09087234d44662799118a6af15342e353278ae2172a98ac2150ef225aa97ec85d210309744bc42a7933607ac4b1826506223eb437e90812c460d5c36b87830ed60a9a97cc49726f2124a979d0d5255b07ac1785213934213dc48951d3890a47462ba8380a36f074c0cc51b3805e58ea26ac41b09a91f1e76e84711dc511de29384770f8e1f8225cc38d242612e217cc6d705f13f6e20e8fdaa34f1bb4ac951a38a92154c3164a2b863a28aa8b6ca8913760c5410a8a789f03190c3374e1d9f02387288bc3f507e63702819d11707e20ff481951179ffe0fdc7f350b18b4e0f5a641d44103751c861f78c828a7308f46bb436783aa14e437191170e420d9c858812129fa025cb02513ba7865692858c367095e011490381ba9e2f06bc78b82891c85415675e856120a93f461f883fd1da91c868d68fd10b9a0284aa54095804a07a43908094a14715842b5904c9fa342c488b81d51fa257e4851840ea2433d647be84691c3d428e1dd836300ca01bc89082cf240e44ec8818097214544ee1b1902d1fea0fc46ef8097211e5932890c3bb06c601bc890806f2206025c0be81bb22763dd415882eea2770fbc7ac908f05dd440e88183f707de36ea890c2f11f0d447e88f95c120260fac6e9511fa05a377c1ef901ea163))))) (q (q (q (ReplayFast.packedGroup 6 0x24143f68a04a567551c12c878113524acc4dd5231aa1e48c4a4b540d80de0e741789063116a504ca87940ca827079ca604c899912191c2f8962705761994178426d817e1a1412183bd0eee0eec136940d9b5e3ecc1f88f9884db01bc8448453017e1a140358215077a1ddca7e937d06c601142c29195021a16a403780ef055a09b42ac950f0b8a45b412c927b26d6546c16c8e1e88a70eec05f806f0b520ef42068045002a0d8c8d985852b124be4342824301da01ac1c78435042a1ddc06881bd26fa42248ca838326f216dc22988550b8a50345ab950f22da39ec12c927aa81b01bc026953f1cf649ec94ec25914b51dde0379089008a0d8c8e7811f0eed1a161b18045077a01ac03790890d0a465690381d30376034404b908e8d0b1a14086868500de422403580bf077a0eec0228363253a59940439139232a46cc8f6868126fa0c3435f86c309194a762e680be8d0b02fc03790890b0a0ef41dd86850b9a16a41b18ec1253a1b9c3238559081a15c404392f8a53b1a9435584969d831ac435b849692ab190c94e468592aa01bc844806b077a01143428ec12753190c93ec6ff0cdd3b0602283bd017e01ac03789550b5242242c283631d82005c8478d3d029e47b40dd82bb0186191c2ac810b24fa4e76a1895c4a4fb50c49ce825326d64ea2342d08906c61a1486a90bf0bf603b400b822104ed1a161b1840d243a021c8ca91ed002e423c9be868492ab02fc03785a9211216141de83bb220e4f3c1598955002a34f40a781bb03a65034206941301de562493e92f90d0b0d3434247c7a2c208043e38df88a2712ec2895413a1120acc178810d2c2a1732a06c06f12aa02fc2d49089056653842b885cd24fb4d8c178495580d601141de836312a94606125825315512db6757822d1b5d05467e082011d5d02fe1de804506c602fc035815112ab005c043840c8eef0ef4061849ba41623d20a8c777017e01bc0a883bd0b0a441c9e7849b16da23d62db840c893705442c291650566593c05f806f2ce60af41c18363009a10d493781bd03ae030c0e982f10a6624fc5888aed139e1bf424d89551612111c57f4533842a092410c8533068d1dde05f81510eee038c07080dd01be01bc1de83bb06c616148b282b3081a06ec2d781d305e204343d986670aee1b842fe8b7a8eef02fc037806b02a201141b181090b0a4f3c9038d2c8a67598c9b140bf877a4f9cadb81fb23020934299940d017e216a299c0452b6e07ec8c083bb0eee14cc038477782a2460415e83bd008a0e3c10a85b70eee23d420e88ed119e1bf40fd804d00e259d401681192a9e092247ac8f504ae2f5a3bbc62522a21ddc467886f118623e493e94128eef095c5cc8bdf1416547427b8776ab6f4604b398151077a08444438a4d017e02ec20e96772c8e0fcc2068a85042a16dc53a862522a22ac44db95b70eed59de443841d2c8e103454282150b6e29d43129151156226dc378882aa3030544108918107760ef4881902ca30301148c05673ace608a40a883bd008a0d8cb3b806b0b0a4f3c90e840d010e005c0a7964d20fd59deb398045230241fab39c21102a150360e481c7119d05460a883bd077650349f395a52cdf50c49ce51ab8e0646aa0a8c151281b0eec1de81eb27ce56944b0c961281a0b241618b40aa7f30245e4898b16aa0b5424d52039d7a3b642348df882a319b42c29127077a0eec1b190892c621c0ca9f800f005a00bc035824d043208543d9966502a2145c8038f3f240659ccb37567590b6095c4bb5673a7ce57b4a189120acdf56ec9f38a8514c20b54ad255bb908a247412e8926aa7f42241de804500e256ec0e9903d2a7d59ae223966c82a30544addd5bb2cd65992b36c12125a159ae8938363211258c42d786ff2cd60854b36966f005a59c61a38248acdf0d1c0538248acdb449cb1886ff008a0d8c0358017207a0d1c0618248acd70934113806b23da423c80356698cde599e37f862caccb0ef420655bb877a01141b1800d002a4abc760c22124393afe2f7845a82a319b41b1858502a21ecc11285850cda0d8c0a887b300de01b41dd8045002e19b430f81d9224e4294937848f0b5e4e8a0a8c06f00da0ef4022866d03b2449c20680870b0a0d8c00b926f0b6e16bc0a884c92cc614622b3d5bb0ace3b042ae8ebeacc7185c30e8558a3b700ac8ed566196ce107445951dba3b60dbab2fcedf0cae3b8a9dad3b5209556967ba95a51eb1597637184acacaf075c068564f877a4f9aa06c953057e25da9d9c25714c123464688888a0fb0854a8748d1a0fa096c12c88d0a0fb23dc12b8bdc95df2bbc83e940d276557b64718a9504ae2f22869c25b04ba29f224dc1190276434c24d54979222282ca4b8a2ca46348c45b78bdf29ca267a918d23116622ecca6b8968abb70ccc5ce553fabb603428b6d16d0b7e0cb4af64fcd9f9a54fab25c6410c9a0bb2b24c32715092586592896105aa2de2b1dce6f08e6413ab11cdf91dba038c8a556199e4247c46ab55db808a0d8c0169648a06740cc6f490331bae40cc1f78dbeab8312ec24953a3a7461452a53cdfb050a3a3a1cac363072a529aad2c3ef1f0d53861b18395024212b42288558a8835384a20559387da576aac4c5ef1911544603f8248a9c30f641f28dd2a883404c1f88dc8a62f01fcb0252bb83fa43b62b790ec8b1b) (ReplayFast.packedGroup 6 0x97caa18d3514aa0c5c53246e99d863af2229c12b2112049c2c084ad220e01141b194b32a9601d401895e10b0a085422984070192495437492150f4617344064453844608549be80d1081a074c1789215069a0c3437084c31e5e504a226c0bf008a04ac84485812966552c03a8031005e57840938585041e435422681bb0192074c20685af095a40c4a5b821505fe114c08595c527f608c4aec8fb288a719b43108cc12b124f9c229444d817e04ac84490d5036a113485f420f817e0d8c0958585211216040938077095a083c90a86e901924bcc178840d0bf6525c5bd46e9a5e6113615a9030841f083c05f812b211201dc02294b300ea00c4017844d04b21ba4068840d26f6074c9b58b430b6d1ba609581270b02552c026840701921ba439b4757842a59c2374c127037649541278127095a0e0c81887570dd2093c799892d1e2e2aea3abc6e91e662b0a374c2490d5705fc406444d841e02fc0959089024e160403b80452966552c03a8031089a1aac20380c9037620343d1817f04922d9c9bf8b108d5701dca59954b1862266402680d103a62f5c51b8b670d331bc4722444d841e02fc0959089024e16042568077008a52ccaa58075006200bcaf093df0b0a0d8c34c86e926fa034420681d30f4616dc3a2844d10aa1ea4355857705b21c1433295e68dd3552c09581270b020134209840701921cdc095812703764954406812b024e12b481882bb057a072c267817f0492089c2d686e70dd20e343f587890f4a1eaa39bc7a310191a6603b8953133e53044bb824b294a0c9c49f877f042a09243b88969068e19dc0e993610375083e05f812b2112049c2c084ad086a01dc02294b32a9601d401793df009a16a410786990e6e133c9bc87a3247e171c20681d324aa4e1c2a68413206204fc25e868b05761b9c15e86e90eae53041c687eb0f121eac3d289772572267a3d5cb3116822dbc18b94528f4b1e945ef8b99063a48823d2d45324ae0c445db475797ae2ecc4cc8b67185230c492b867916651cde34c820f06c602fc2c2812b2112049c2c084ad076e01dc02294b32a9601d4018802f2bc201341c184970f4a1cdc3e3898b181e2f9c60a86f529a51cde05f90890b0201dc02294b32bc201d40178031041e1a643d2873706c616140958127095a0edc24b954b0cda441c9f487570f52382c72684070402173483e8eab1b191ea64a98b5526da278a3d2c73706c616140959089024e12b41db84972a96104c9be840d0d561b84382866d220e1d5c186952f16ae57645f346ab8dce130ca094699841e0d8c05f8585025642240938581095a0edc03b80452966552c03a8031005e01341c19363054e125c3e3898b181e2f9c60a8bc903921bd420a87a8841f0d8c05f8585025642240938581095a0edc2d48077008a52ccaa58075005e4f7c026838304b21a649bc840d01921e94209820f054f1adc35586e6841f049c25681bb097a04fc267824f0b521e8c2e39255223640c437382bb054e1ba415e820f11691e9603b80c9099e0114a59954b00ea00bc0959089024e16049b1866d220e1e8c6119255029a1e945df8bc5166e2e444b6951d17791e962c98e4d16522d1459e867725f91e8ea9985188eaf090c1a6469986c602fc2c2812b2112049c2c084ad076e01dc02294b300ea00c4017804d0d311cde91f819c8d33125c12c954b07061f1ca8d43b78bde0bf62b88910841f16442d885a90b8e156c36d944d12a22d245b58b61165e0edc33b87a30f4a1eac3b887d30ffe1d5c39b82fd096e1a6410792e902710a9e72685910b260a9c5fe8ba517ee3014a8ec1cb063a1352a7dc32129f5546e4b78bc717723c5e0e58f16a6ff077c9bf54e18efe1b5c92454d383961ea2a60c1cb03a225daa4bd4310215504e2f9845a8b03160432692eea7673f8c81784731cb51ea62ca87a8943f134c27684e5143d443627781c522194c76381866ea567160432092ee9d873b241f28d80835f06bc761527383ae57e28edc8351561299e16a82c314cd16962d286e69d83564caee83f51b7520b608b82d124e509b62a4931c83cf15bc8ed40bf817e0ef41dd839d06c616141369089208220b49d9824d0b8a55dc9b986472c1a0bc446886e704863b0435892b303ce53029d9c26d246d20b605f882d0b9948de91b93b2a81b56ec12d8259109d4fc62f7862ca56757b434293f111a219b488392b2a7672d049d988b2a56703ec644ce711bf20a2c706482d808a09b4038802d001e410405f8c89077a0eec1c7840d042a169c2e393190a9a4be413b913f105a4accaf6482d905a45ac6f083f1205d4ace73d9237a46e22a493dc25b14ad48de12c825d10ed079ea3b81e724630a5c1478fc4a40b481469e4f1f91f2095c5ef4c89808a09b478f4a7984b22322488c5a90ab11fb685f94b725e50ad615a943e8eef4fdc48880fd12a51a16b3a892684db01141b1806b0d0a09b4957445395522a54493936d136d09b61de806f0d0a1ddc06881d7037a53f41b180450b0a01ac8449195017e16a42d883bb009a005410a824308a642fc2068c8904da123497c84cf01e203842db8501281a19b43218667057a1ba491887ed22da16fc12c927b0636576a3f6d2b30fda551c12c87870fce1d048b48a79246e29ca3f6c7ed17b6534c4bd47eda9f62e545cb87ed12c94ace9598a09141e)) (q (ReplayFast.packedGroup 6 0xb0c7d654ef81f60b5437e832529dd59d62b98362ace707fc1008d58a3ab1c048ea45fb81da17ec9ad5671875e081c87651798ad645e296bc48925ad39de2568121021d39a601790ac9ccb0afc3c54e399cca39dc734846d1c7139de23084631c8539967328e76accb17440838f3ea7f3020c0dd4cc983860b546644afba7f22bec57b4f6785423d9a9fcc5bd27f1598e06390d8ac9f06ec90390acab5f56bc67c548381f2520a631c1c3062a318c8b4561f8a1a125c248845d020246a2b06d4d70cd558160ba90acabf31d34af6d099265557ae2a9862aabcf121c9de55e5802a089a90cc00b2431577642582bf109d57660178d5eab9f573c16c82d312d9573e48f82d514f557160178108a587009496146138ada0a2c30955bb802a1172512c58f0b2626e24f7c9ef144956260e49588ab6f046490a559383960b748c955398aaa15342e553398ae6172a936c00b267120a627e8536904b20a43be88250f9e49b2a9ad539054254d2860c00d2181563637884f7011e242a6c5c4eb28a519163228121095535de6bb8da70516362a700c2a11c01562608c8e86a89b050ca264969838213dc4b45577888612aaabac2971169467e37c919eaacb13ac5ea51bfa37e065aaabd207032d553e0a5833f236d550e216812aaa7f3adc1468e80aa674c5429454dd883644c298fc0a301361742875c4430e8a1404a6e44b98286071425c474780fe4c7a322c4a92446191413a41018ae643aa000c001000e04021c5c747071554be6a78ff5075a40b2a85c67f0d8d01f603e950aa5f7076c97d459f89f614d40db87448b3b0d040ce40e3806e038c240810e8a77167c29d859c9023204408e491185a644c21b1c363122146561b1919485fb0d8c17e551d86c6598aa8dc3632aed3cbe1b18f2ea3670d8c8d947b386c61eca297c3630a5d21561b188548d070d8c341415586c605526cec3631b3953961b19604a4130d8c904520786c6481aa30c36328c1535e1b1961ea8170d8ca05414986c605228fec36323f94abe1b192aea54f0d8c95350d986c643628f6c36323d946fe1b191bea39f0d8c8e7514986c64522367c3630d9d44461b1911090630d8c41850ff86c643fa0cfc363033d02be1b180aea11f0d8c84745d186c61742317c3630c5d005e1b180168ab30d8c2ac42a98f061dfc3b587710551356e6ad8d88a62f0d8c035931701a150ce08c94329b8308b41178dc0a6ff179c9bf4737861e1cda390c4130e41197e379865ea25719fc8954e578dee395a602c02b180930be0e88c2ea9a718f4b06523b8dfa57aa848c07f247532560668c94995b033465649ef85ba27ba744c1c51d1140de0e79090858b0b1481b547b838a51eaa2cc1cb28b1395e1718e569217072448554c185ae559289bc2dd226d52de16a94e4a94b0ccca6b50df8752437aa03c2e3280d155e3238556a92f13ccae7470f840e1c3aa48c3112b194ad616492b4a74f1bdc9d353e385ba4f8a8f7c70123dd513627192389d230c4415f8fac902b37f413f8e909023204440a4fcb8836514a784cfcb1d620a2c78442f98cfe1b22154c2f90551503622f810b070244829f4c1d50a12065a351c64305d11a8635186d10d414c5630f9314a773063c04091c49eff11bc2348f7ea6ff0a2c961537d86422d12869c1c5038607044664a79abda434c53c887e8d0b5034342536186c6186431092a6a5fb15ac1b752e9835e555c726476f8ede4a4291dc2412475047631d811ca5170e8478c45278dde149a936c437093a069c88a524b8c720b2c32d523fa0e63682910c6e50d913ebe12080ac9f2b3e547d78f9f07c23f2262dc6f30b1e316a08ec4370239485e3808507231d48560e593b8a2db0b6417288b4a2d755d43f04775a9221dd27d8c3e51f6144261969239241e495a840c8cb0a2105b60e1814302d941f633a86f10d393f3e1448e2c9d933af476483e11db93c5e33688b49de33e941d08fc0873f52741cf83ab2019110628f851d08813aae12280ac9d3f076c2b485a3251607a2749c6c30b8d1aae14e829b1ce116063558580986349b46188fd907d636ea73dc51511960d1a6c1d5e51b063f641f48dba9c2b3d6413e8f109bcf3bdc1458f8898630f8c6184d8387c20fec6e44d7d9d5e34ee0ff8d1c98630ff46e44c239a5634ec1f18d4e980b15bc0f24bf78dca1b843354bbda2d63fdc7388469207d2e963348b998dca1b1a5b0d0811c292cd615981f896673ba474682811d3d27fe6c18de692d3023c778481b837206dc0cc4467a0723fc4233904886cb11a4735436386c60d9420847c7853a3a2a3d4cd7d10351e9614289bc8d570cb42df45818b7e27fc59a453385ca0b844bd45139ef63b5c1478fba88a7492ca0a444d8cee4422107c67f2c2a116a05fc20f017e01da1dbc25d1505097e7188eb505423f3a107c44d220e02fc0228363025642242c094b32a9601d4018802f27be049c2c2820f095a114c12f80d1081a48740e985af05e214cc90a83b725f2090c8b68513242e2d5c73d8a5a84bf02fc107844d08a604ac84481270b02441c0228363296601d4018802f00324f7c0588585080e308c97992150d5634f41a2856720fe097a355c0b10f4a3f7c35585328f4b0864114923f0b8e156c12f47378e6e0a7470a47378e6e37fc1438dea8e6f0a1414f8e9284bf1ba40f2874f0ebe) (q (ReplayFast.packedGroup 6 0x20cc2b981ef045250dc3acc5a90eb1345e20d88b084a3017c187825104a63ef2419c2291a2e34a441983c50792101c02f822921ca360a75bd24f030605dc9ad4d1986060d0a041c303010634f268bc833042607ac0f7805f045216a499a90e51a2e0bac1a6951d1a313646129945517f534865e09451177d346668d805f266a08a41a182ff1a3208b46f0828b1b21346e5a58253166d346676e8d8107f63af268bc83319df10b4067483384525b1411488331a5216a40f681ef00be01fcb58909124d60c0c67785cd21ca031cb3186b923da54e49a581bb0dce125ca148bbd094a44fa677c05f045220cc69485a903de5ac403f808904260af40f59517221e3ae4487812f04a62efc5008b7312da1be408b915b28520d34361849700664e5a5f8d2d5251120ce4198bf097eb1ab435c86e697e308a43ae48338ae2511411488332c3e0f2259ad67d1f312c9e5b982c312d920be95a89828f2b0cd44bd423384663472024c049164d099e1338102874f0e9c690882f1a350e9e3ca8fa9074e3eda3cac795105f0e941d88d189037024c04888688f2b0ea47d147919bba54046dd478fab463d1a3c2cdad017602dc68d475b8b062cd23acd6bb0b911c7e38f825328d91c7e427825512ed08fe8fa82b70b4a1562119c1311c5908c637f86c68457004ca72405f80be5aca097d3fb17f65ae45e08983143207ac10986fd17060af41ab81170f061e1c8ad876b0e822f9c948934526be2fc43a28bf480bf08c41148d172d8208c468b84130466430c2d88089045608a42e6807f0d1a206c05885a92c563b242e58def19de3a9c75996a70ae208fc014820d27f63adc3ad8759042611cc97e87e70f0a0af43ca87910f1e1c7c3f9909900be20bc9ee812f2a8a10bc5df481b8b9a10cc05480ab03aa142c019881b24aa49aa764c231045201fc68b85cd0466430c11585a9018e58ac2e5926b0ae247b48cc93c5080e04ac21790810d6e3b22840c6810dce1b2425084932101466611996be9a2f345c118822900fe4e2403f802d29ca08a4061926b240a053c07291410b99345e1198231218616c4044822b235a33bc7568eb31a2e02f410685e111b62a3c88780d304262fec5e081bd057a08fc37e919906ad46b61198231218608ac11485cd28ee02ac8d68d291e52510aa3bc229046201fc9cb809d0466430c11593fd28ee5ae2754c07f272d2db60c4817d03750bf6b5e832b0652289a119d6a5046208ac11482fd01625abc01a96c516da33bc75a807f015a074c069962b077208cc7598ea92d8f00749984b6d84562db2b62c5a9267158ae063962aa3db02740a5924724aa47b483085d12d215abe17e842d2d5d5af65e6833514050bf611882292d560bf4b59c22b16da3aba119c22b1bfa08cc6f742fd845208c4b5996a52a72093403f81ef015200cc17e961faa72173439280ab078a101c8d4838f08ba587c5de8896906701fc4198b68ad5f0f24b52c231005a08a4b5280c527215a96b528233046208ac11496af00de5af477056c3ad1e37dab60c0c52d455afeb5c825314020cbc59b56b994320ca45e056b18ae20bf4b5a85c8ad4b08ac757562b8066598c03e9060856b4ab4175422b845e08ac15a8fc2906701fc4198181008e43629adc12903753ef695a88bc8b9f15c42e74f9d81b258aa69dc0e12d110ad67ce8231218649acb5c85a9045608a49ad80c50b9a031c2e58d3b0a9215c415a81ed0426598c7cc822b1f7a52ce68e83af1f813ef634082292a7208ac7de87010d92141c5ab942997ce094c5dc535b9f3a08c493596b9045608a4a14969f2966541c06982132282074ca9c934b26b552ce03f926b0186502c317920501ca4502a14d0c321da345c9fd50ed808652ca7cec39d2d7216a41158229046249ac7ce806f237607b410996a50b9a031c2e596632a7215c42b98f991f7b07ec7de8307037603949ad4fbda282491c5b0815721da117ca1485112d623ef2b52c1ef00de54e4b3a83c884df09bc2ac4f9d846249acb5c85a9045608a47ce80c50b9a031c2e58d3b0a9215c415ad6a50372476415a9140ad4b01fc1149255037602b4183803316c23eee52b825314c13e7603f85a92d7a034c0e98d3b2d4a172c056857300663e747cb8e290bc22a72715ce2b1f755af603f926b005a030c98b814f240a423c07291d922821c42b5dd4d722215ae6114823124d609340f585cd01561c94923953904e95ade37f866aad6b1ac4b1356b3845208c403f96ad2d5e0f22b58c4731c715abe11496a304615ab601a80a8ad5700d49c856a9ac4e1562b53ceb3075e33bab52c36907915a8e0169390ad430a6475b555daaba2f0ab4fc2290b992db61198ee0846308c45b6569d81c2005a9f8c57508fe4fc2b4dd69b2d3a212407e8842ad3b03e407d8864ad37214c45680f710d55a6605786c4ad2f055426456958d06131ab49c29505323b8ab48c0e502515a3e14a82991dad2c8659d894f05922c82b46c0e5037538ae1508e2aad170a847e251ffa05e396c8128dd3205a47fc7675689a3ea09d28ffc0d923fd5a1e644968585425a0e1448f34ad030a2414a8ef69e47396c76782891e45054e0a9814f002d59fe335863d04e92c9e2538b26acfb34741d18fa4acf711fca244d2d9a5a496a62bd0c30ae6315ab3cc11f01dd59de0e99254aa7f2d84a9f8dee9f5b) (ReplayFast.packedGroup 6 0x4cd405f81d301a2010c097405d8092017405f822900fe4e2c207405d827608a4024824d0032027403f81d300be05ec0dd908f212241847c686ff00fe08a4024824d003202740e9805f02f606ec2e8908f031a017483096911f760ba478e8ec7045a093e2de9384845b3a8c3868e24827708a4024824d00323ae403f809d03a6017c0bd81bb0ba2423c0c69091211241847c691d92d2215242a88553044e0cfc38286271f7610c4a3a93fa825f49a4216822c8033006402e907e8033093c114805f00fe42449a580ad24b6006401a802d006604bc0ef824f04524d2c92d807f015a006401a802d006604bc02f90910092093409d80c71f760d0c17f830303760ae437386b51911092e6a78ff5075e412a09dc24f04524d2c92d807f015a006401a802d006604bc02481f500be04ec12582ff25e60f241cd424b84524872097c05f212201fc1148049049a092c063812f0dfe3e32097c22900920934058805d00be0bbc167908903f23e3478e812f0aa21ad411382ff060606ec7dd81290342393424c90de845b08b49fd424f80be08a41a6424b8092422409d41df8dfe58c209dcd2507864fea02ec05f2d3e1ab435c8229010601243ae824d0a921b9c02e834324d6074c99a8fa901a101761148049049a1d7402f969f0d5a1ae437380b10ae615247dd95390d7e1b0c04182ff067e04ec328864305d2453c8448f8d1e3a00ec92d92191c9a06bc82d81a125d237cc02e913d226504ee1148049049a1b9c7dd82f10276092c12781df1e3a282c5998fa909da14dc5eb413b8452012412686e701623eec09d82b90376075c7db8fbd018e27fc9a789aa93ff024c27689fe9f7b3edc7dd8229049a017c1878fbd210243c60679087817e103a840d34b0a853ef60d78e0b07da106c542892727d6437209dd14f21123e34327925b24321264726905b027606827ddcfbb0496093c5a04fb7a3022a0a7d4d14701920ae40dd4f8da28a07e2322c7970c893da62378e389ea338e42398ffc8457002c1154f15a3ee19242ac4efd9e2a0a247204c8999125a1c8bf8ee29d9339340d783ab1c152296454884905922292754c4731bc13a6633694089cab117ca098bbc9b830c141a24da7aab633326c8c8b5163e4a245a94d858396213a6b2d12d1999358607d86091ce134fe937913e9a431aec3734cffaa7a3952643cd611ae20f8c6b24349860605ec1a44bbb977611bc2388f6097773d6c2398f8c905b11b4710464b8cae4112323c47308e23fc22d5c64b0c8e1562117c725015204a4a8640798b561b9a024c04920fe08a411780792d4508be024907f00f201241149437190e20b4b5582291a52017c0c99297086608ba416c07903d607b4114882d2d56017c643817b04520f14392838f26b520ce2729498905b01e402f8229276108be9fe822f2a5d1fe68dc908724691c7e8be93da825f3da41178e9880f3012483f807900c601bc06280c300fe04bc904871d8256103a386c2891df904be03f806921e101e6024812f073a07b4109805f045201e4a1b907f006a01fc848801704aa08d40e9818d03260dec9378490846b00d493f4079825e0e740f682130092017c1149069025601e403f9091286e09543209363069a074c90440799b0a01e41d78dc1046a33fa129d63b1fe904ee86f8df2825f012483f812f006a017c848807f04260af40f681eb03f608a41758255027646ec8f19299015904ee03f8035002e017c84882290276104c0639663015a4f3493781930376422c24880e523c60ee4129413b845204ea12ac6630cca1b9a129c05f045200d405681930ca202c424883810ab6152c9b291ed04a606846f98e4d007a34fc3fc871d00ba0074644425380be0c3c1298b4116de362c5b3425380be0c3c1298b3d167e25245a281cb09a904ee01a8ea8825f017c0f58213009208a409782eb21221c0c373918f0cc6064c2bb83430446535a097c1ed03d6084c024805f212201fc04482bd04520baca228d1b025e104c06382550c8204ea12ac70d105a072c6c88d2116e61dbc5dd412f8e1a20b40e595171d724f9c09742518c821b9a09dc6e724121bfc1a64049906608a40f785a92d6219b40f5813b009208a4577871f27de0942024c2292d8a08a402f8833010609540f5813b073a5a7c35686b90d861b9c8418da7019206ec02495509b4f1b9c1ce8f510256103425081130b6d08b66e2822d119f3b7c75e83a11d8920ce10882548eb300b43a3425583de04ec114943704aa15cc3ac425580be0954b4f482f99f23b7c1d78ebc84ab1ab435c839d0dce1904095906884a3094412a9421250e045c467876d0e6a48f209dc13b04525b1209dc13b1b4e20ca416cbbf04a62fea09dc13b045234a409d883303de07ac8b2882f045216a4b58805f1a36420ca02882d0c0e1814a148ec90d721b0c246810b0be60d8a764cc0304a62f12417c22903de16a4b5881eb1066018c09d805f018a030c93590d905fe017c1878d1b280a393470585e1170620bc5e0413b906604ec6d3c21100be5a7c35f866c96f30054094413b9d9220cc037804d03d604ea416cda7045a3a9209dc22900be2bbc38f93ef04a2020c12a8117250e1db439a882d27da2de444b8139027603c4ac081c727d223325bcc0fb0271095645c825516f13e8e75e8df908de3b72764c229106601b403793909067)))) (q (q (ReplayFast.packedGroup 6 0x375e1f28dd6acfb277c2db5677a9a6546ab31c5c5213d594e844840eac77376c0b08e6aab970864ae5538ba2721042976d2ed27162b2c1668932ac433fcc73684732099587e27484e714392a2e5f38a8b04b22ee2a18c57d23e540fe230903ea7fb16a498c5133a1824534a72509f8dfe4ff2513c9f7144e0c5c501500ba13e44ca51dd0451fe20e848054a25944a28ec2ca89b6a1ef50c487b561983e64abaafbc5930b1e2a1a7d4c5710d623ea2aedc5492ca5572e0fa8558a6af15549ab514d801e45324ebc45f13ad3c2e785829b05063842785cf0b051238ba8f9c20123e53b0e66c8ec2a9e755540118d80a907198c2d287b2a7d706dc0ca535b837e520a25cc4d70971209626d8824a4971baca79420f8cf6083a4e0c1bf27d50f6e20983da86270c4c4e0433186624d6a189c32306250d261208348a033090480c45f98dee492a130c01904c10c062fc8300a0af071482b48298e0220a2041c243010556ce1df95d2ab5312ec23c854b07ae00542a6845aab4701b40338016a9e70b44a7946db8de61b6a107c6e5041d3a1e0e48e8692bf0cfc4af53eb823258828b6d16d27d51dde22f87768a470c7429143d99eb23dac1ec8f749827304c2788a38ab0f497c6098a20aab7367c1ef8f6a952f0b6c54b510385360a74713426fa2063fd46ef83f12059053e0a7826eaa7b3fc47fb84711c754ac624984970a061172730ce61256150762f8941caa5f050491c4e8d853a0a1c7465515aa2a25d459f82d915055456a8a82d505a62492a8ac95105be297aa44c2df12953f962c08fe4a02b423c15d42e585ca54527f2d2b717893756a448d4c87eb0fd41f68da89a430f6c80a8dd507ca3f921edc3db1a413fbe4b680f714013da62328f691fdd343668681ff1d35459617f8248952f2a5c53e82e312410b968b282df05ca2f62a8aca8315560b8c492550d85b6542eae78a58aa03146428a84bd092553a614e82831e69263e375898ea9970b745e554b585ae0b544c6498585aa2612a50d2c5057e0b544ad4f6d87c63db2a4ec085037552664858a5ea46b48d4546945314f552464d68a91065a29ea9b4c57d2c3127e64fc9369167e0c6c5cb5369a6d20c9459749f994124da44fc4c1389e613dc609546d838642ca907c31721652e865ff8be5177e2e84ad48b490cee182425a50b38de242ca7b1cfab1f860f8c7cc417197fe285c7b18bbf282a13dc907817088a72ffc50b8bbf08a651b2a3bcd351c5a3abc1448f06a8eb3f047578d1d0e1e3e9225ac6f1096a200aa36ca1723c22e82760cec11bb640a41f88ff0a8cf1b34a85851084df0874137830ca6fb4df45945455a922576a8b5d16b1a3d3ff62c090dc9fdb1744256496ba08a3b74805896b1a953d467fe8f511fda38e292dc9db166e0cb45a7516b9f8e3ac45ad8fa6a2531bbc8b5838c9a43496c8948d20a757190493e5399a7564e62a21d4ef147950e617194a0a71303240dd53859482245c5288a3d148a53a452552d595c64e2496a4f159e2a1b9a564cac9270a2ae28cad19512794d6e9ad94cb15e14656499894328ce23fa5e7c327179d25fe068919512fd50a6a6b9614a83b17bc0775405a9ae4d8a9fed4d71b961a943734301860209ca9fdc097013a005a9f7cb6515f94fb6106820119f14f162758af0a7630c049ba535fa6be24ca9cbc34d2cee0d12974cabd25d22bca9c8c32d27194e2e16f82c7125d4e264e2832515754e1619689bca6bf250c19688fea6b70c9c19289d2a69f34747e083b11f6534267a58e95040e3422992c03529694bf687381e8a5db290448b82c9147d4b56571938d15e93a7e1ae8e9e96cb1394a1c469b8de21a6c5b29256a4b73f948948dbca46b2a4454684ef135948260cd819d005e481a902ceb11a3e081c7e351f78662276419589e6a35b134c27689b2863f0c7c4ec439f89d60e7a4ebc45917790c4e189832913ad02160aa80849b9b0f646e64db789de2842351c6a30ccd0f6e1fa83db07da36da8ccd0e326b52a8e27684e5135d0e9655184e113690e7e27b89b485c352741cf8fd3074a3fca16dd16d05c20b4c16d897885c322d417282e112913b9608c940680b7007c02d4d139bf611947724d0bab66342c1d883ad1eb9342e68583ab1a254606852926f092537666ec8ed5046e3ee28bfcd7f047236b28bec5ad0dcd4596ae58974a27b08dc6d2506d847208ec6cb4dab9b560fac836500f9232247416b89289a9f22d452b8a5f278224625c2cd4f20963b84387900e85972e144c2895b059625b2198c323065e0cc4507512d8c8204a2872c9db09da2d225c2d32505920b8c5c250dfab0e0baa7ddc0c31f753986b61968f052e3982840c11725da4a1a80fc1411d11406617f82730aaa4d92599cb3316cd3ef684782ec9f774294317456f8ad615bca8a8eee9f6f40640b84fa98b4a172a03ec03300f93b1e09895f69c4b0f8480f4dcba9ae199a692d41d209534861ec8dca97af43948c74b79812e4822599c99901ee28da4ffc5d1037508be0c3822e92ff5434056470dac4e4902313c01116f116ae2f9913e8a6f5aec17543c3a7ee1ddc4c54303ac4e18ac2a4864e82b308aca868158859f074c0cb42b98d5e3482115c0c7037504ee218897e825f16ac373405f8dca0c0415d405d802208aa024cea51cfe0a346f6401980920174114824d0032) (q (ReplayFast.packedGroup 6 0xa74ac14d219c563ab240ed0310e6d1c8640e87211a4136e6513832d062a2eba690d1171ff60fdc6de43db87b634846e38db89ed354a475e4f51a8c21b9a76cd4971441376676c8df908d63b8a11ecdd922fe08ec11e8eac8d171a2c12a4f118b86598a75dc0e922911cde39b953e9b9b0fc46e642fd85fa2c0c572832d138d3ace7858eb29d434e5475d4e398d621a940974dc787f6371a69ac1b927d525fe0c5817f0375155e20a95d4893710545b3405d80ca43b402e42ef9a6a3d1c75782951c5901ae0c3817b0375019602e802d008601c4061806b239e019406282ef207a594a177c2e900860174016807100d6473c06180c50562126a035c05d005a010c03880c3018a4c5c05f801900ca0f04b62806b207a4bb4750406b80ba00b40218071018a030c4bf82e880cb01ac0328e39077e0bbc178965300ba026401685572182572a177c01900ba01ac06180651c720efc016939d2d8a0bbc750d40321ee2932177c97f05dd38e602e80bf2bc601aa691c029223933fe074801694bb3ea42e6497f856225fa34bc6971dd101ae02e802d22650176843805d210e2974064806b005e5b6c67f806b005e348a67fccff14ba01ac05f80651c7219b4241884100d6421c52e80c9005e4294b2780172d4a189a71cca5d00ca421c064806b005e0ba4158964e99ff421c52e80c900d600bc98896da94bf0a2c77d4a5da08201ae843806b00bb017493448319ea238e42388f68897b1a948a28830891f1c0c7c0406b9d42421c217806a86ab0bc417487030c86199a176ca57271a297a035c06b097a0bb424782e9224e451c8a785490aa6599a035c0bf05da194425e8ea1091e45343219087019200641aa8a5d24fa40f487b805d270a0854957851700d65a0474e88cf2b9d2976750848f05da12f405f8651244645341aa90870192297407d906f085a57847888cff0c3a572a788c0fb0be217bca0b920304020a24788891e99ff03ec69f933f24065af467f82891e22260a837c0192d9a4e14545d3bf127d297615e8ea1091e0bb425e80bf0ca245341aa90870826297421695e11516233c14d93f32db233fa788d41725163c4267fd6bd1e65297600c8ae52d9a4e1412c8afe86ab02fc91186430bfe421c00c8413009a4a7467f927d21ee28f452e8a5714be299448c821506aa489c33b8a5499ff4a7405f92230826013415e8a5d085a578491f88cf04023fcc2349329207512f625e82ed0a070ba433644bd85da19b41568c8920e60bb433682bd1d42123c05f9223210e0324209804d247e297494e88cf05622ef410093892b5612f48b042ed891e41bc1768503201e33fc0858661224141be843848f017e104c026922305e243dc8078a5d19fe387c74e968108b24482281c2f1201e33fc7c48f5908e6387a247d3111d42123cb53906f20e6578483b93df0c3e421c06480bf2dca5b7cb7382151fbe0d1c2819665233205fc98756e780324bb4aa88e23045a176c57b56dfa6225b7cb5356e5a47e554487b8a529237246c15f891cadc71e5c64456a7a622123c336506fa62241bc24786190c42117c00c95cb19fe43dc7f38a3ca0df421c05f8ea12622123c064903d20de4f7cb714503829a140a837c0c9207a01ac032866d2d4a005a3d4d06f0f520a5464356a583ea08943d9523f966e2d2c12c8a588ef32d3c595877913b5123e83995e127be02fc1749223091e4c427e8d6bf0f65123e247841104aa3f42839cea1085a421a6cdd073247e5a9c1f08d9a97bb2f74b5245038a060b3a988c2f108be403c67fc0bf2aa233fa860d00f02152be65218af90b222bda750c0bf1d4243043289310a1833a848608685246e403c53c80fb1c3d3a86b728077218219b422f839d0d0a48dc12682190f6607d45338cfe9c47388c75082891df55996420806108f65992533c2d914cd5b96860807708be0e748078cff9f0a3a74b708f58990f321c67f83eb07fa38d2860d0c105e2194405f93118d0a48dc53c80fb229b38ec6b58e491cda37e46ab82012621430617890c105d209540fa85ad0f6543068a690c1017e0ba4b71d2231fa21042b70c0190402079ab6fc5a909855b762d284c2adb74294087519ba6f215548cd56d98cca5ac498c86a503bd5b5e55c892d05be28f2b6ac14322115b4e847920b0376051c28a568da0ee03a6074968c891f10442db84bf091d4be603c83d685a70b6416989329fa34be4249855507a611724acc4ff252d0b0616c82d30582256275dcebb1fa235fab68d3f71315591e2f8862cab832ce44a682df14b5542e4be8b4701ee28429e9d5c1092d130e30f9318891f130c247413981ee04e27ebc03123a536e66dc83e91fad405eb23841d0836221a7f3d3d3122d297652e8a5f123250cc52b4dd79fce375c80b529d96aa4a7459c5489aa16573ca448b36aa07111498c500f85b6403ca1c9503150d5b3e0ef82e8ad9b1bfc02e8f8d224e16b4afd82e903ea54727c6d6311f195b2e2b992a2ad93187c3364335866a0ca45a256c38c3a4442ad0c0e12b415b068b28276ad7f16b412a56bda2ca145ab5cc2d305b225bab59c50d09195ac632185a4a9071994a4156af8b9a1bfc7d48666ad57374c80983e920514d0e9a18e5aad4f41cc6cc560d8b8a5832afbc4ed14392f762ca95f717b95a96afb8a84ad3f1c0c333568f877a1042b43c6ff2c19) (ReplayFast.packedGroup 6 0x37c1154f0796562cdc18a89da9db3287c7838ed8a253170c2e2909f0569447601e92fe93530c444d4511796722e4c18d8a0285670acc1754d89816e3622876cb39271a2d4a873c25b04ae2f022fed51b015e17f22cec50d0b39433e33186652db940869c68bb89e0740c466f96b31abd3c062e185c5213e0bc26dad483248116fe4558b3704ba2d2a2c0cf010b7e1604a2a4cc7ab9a331c6da4f018b024df42df4db5ab9a33647d0937f1e013636ae68d8d20420f946da828b1e054306aa986ef0df230ca851c1e71fc541ce18889f49daf106ca8743ed87da3b5a6d4d2c10c250e968d683a49af335e40f38da8a0df1b8c910506da28a546a835c3f12041130626081ba9f6322ac2138b489b6b3ec46da5041830a05e40dd503f9696107c455487f94fa21fc12e8a949c870a6c14e8e429fbb003496c43938d1e0e4c1c78c8287bf3f741ef8dbe91ab2ee45f3825d11a93cee79d8fbea07b171405786c8a0433a9c780828b1f413e5e7cb81e71d592046851856d0ac6400226cca272b0e3b5a1fac4d910210fb61f683f507f63e5a7cdc5f322853b5e9028eb103ce3e6a5edd27715612ed627984f11375119e5da8466975f580c5e68311175d2ed65da846d1dad2ed681f8ff6965f2cbc5ed832706222ed276cca1f1db13cee7e2846d1f313c263719020965f2cbc59f4f0789b213cc51847c78f8e3c22262c0eb09893ba637085349bf737ec14f8eec9d1b124c3cb87368f8f3a3477482831e750a1e783903d050e1f1a81ecf3505063b8a783cfc51e0e0a2c75750218dca3c5280dc0e904e93b5e2318fea9b7b36941f28e5108e64082690c5a729392c8e4eb873694ab58242ac49c194aa348231dcb2316ba25444f0863b1381345e68b96609b631cdc3cb8bbc94ab36f476b829f1bed16b645a8ac3156a4a24496430994aa269418a8a5684f316b418495e504f1133634184cc87db36a46d683ed1b613ea64d5808f10f53dc6a4892349e1f227404789cc9c073c3c14c82811c053c3e719827f1e1d1e1605786c6817b1e1405d80bd19893d0e0709374922b3aa44e147958f2a2454482479586521e524c6c98d12de0b5c4a64d93abba2292593d0cf1b3d206e40d8d92948718fc521422fa58a528459340a9a7024e0a008c0ab015200441174ea991fe0b244df491586562452713d4b91269386603c90fc9b77015448e4985aaba544c4c288b49b4b3aa46b54d2b9a5602dc6dd4da1831e4712439c8732b32219a5ddcfa924b520b65dd8e19105a389a6cbd17d26c92f66275912893373d0c5ec899b12e92f6616e82d517b112766cb849d07f60ff47c5449d9b4a0fe46d0411b823612727b6c68106853d7e4e1808f11253d4e8358da91f3e0ffc7cd4f45ad2250fa7a1c8b5167e0b8c4a8499b85ae266a6cccf431b320fe47b64f439ebe3e2c1f08f709deb295c536831d1511196640786589de71b0c8d24ec58c36188c2ac44a18926128c2504d999eb60f9c7a94d979ebe3d6c1ff8d989a0f17cc22a4ceb9a0e0a5c1408cea9a0f341c13e8d0099f3087c0534cf59de63a5c1458f60841307f41048cf48697041495742c185820d2a676d02d1ba60ffc8144a49a1ce07920d9c5730ff9014e67c81b30e0619b42478ced149200649768053210e463a67ccf1d003233b49ce906e949333e40d9801914921c0c24792ed287a014a524c019273a292267cc1b319f20f22400c801149933b60d98ced19f310c41264ced8366443c1264a538ae641ca1a5c34b14a521f643e8a7b04ba2a3a57cc1e71e850b1e1638ef494cf40f47f34a4f8c1e0f12524cd0f1f0a3d641d78af8948f024c0488860948719041cd43adaa4a0eb46a683ab1a550eb61d883ad1fe525161f1901a8c2b33e41d48ec48943124c24b84a10f45183e37396090c9d14e629c8d97227a3a8a29ccd9720da14e22cdc6150a7e183a169c29d1e8906ce0d98019273a0b4c48b8941127e16447c242d3836600649ce82d319da2932169c1b300324e745218d0f1d3a3e146768d53149e28f4525874b21420b4c5238353071e3d92169c6f30232106c90a82a12b2506ce521839d0ca24304336912700320b4c0858f851a1e3a742b18d5316b61d347b290990b3615e484481df0366290248dc28f1c590d2e533891a859b09f414b8f34858f3dec1458e9a836717fc5258a3d14a2523c19381b3148a3d1c86e8a490c32133c1a5885485830b041668949058e2512166c2df059a2c6a521c0192082430452582d3147a133c74e8a431f120a7486e8a409487042c6878a431f0a0ebc8398f58a18300641698ceca10f15d4839c48506f1160e2c1812aa083410400c939d19da41ba2c1d0bf211212a4255858323b141068209073003233b45215073a082194400c810b1f06343c74e8f852b7e0ebc5ad8f591eca101c85b8f6b07d2367a837ca4f148652b47c2504180320b4a81ed2311d5e0a4c7714fe79d3a3d1c14e8f8885a75b5c1698fe69b2f365c74a823b1e993fee33690c080a7014c6874d17883e345a5d4ca21178e0c545d44b2f965e0c5c5b54fa99f522f141998a009e57035c06c8f2a9e4b0a24780468b8cca589c3454db9978616445e04a279b72289c5e68321172529be18b8a6e9da73c941448ed29f530c9c1928a1c9c570cb4a364bdb972e0c745ed4ba7a56e2e9c5a74dc797722fac1968a109b7b))) (q (ReplayFast.packedGroup 6 0x17f49ab8229073a345c91b81eb048a16a410a82170426067469a827300ce568c03695ef240e03bc70d93792d1d17f68738e330bfa5a846f745fd85260a446ff45f3a2063a9414f8dec854f3e6c2bd90e9048a15ec10a85f30b8a0a9c91b81eb244a41ac114839d19b2461468a8481223617f266cce9d1b3e3e247ac8cd908da0f945bfcf8326ce3daa153c5f30af641ac10a9063249a40c466e85f503d642340328f1d202e0b4c22982a7048a16dc1dc8d9a8be715ec83585c514ce09140ce859d0d6e48dc95395f50be62dfa289c1cf11510b4e169851305260a5c75642d38a260b4c74d4af999ba3f9a2bdc57b1f36299c91b468f95f23a522bdc1eb0d1e07647cd857b20c60854832457b8d1e345c45a90831f3636a412282151c3e3d1c6cf857b13f2058494489d49b53420c789845f03f63e6cab98215244a44a43468f891b3e3bdc74e80251b524c0a719c295051e0a5c7194f13a1063e6c851468fa29e3c4c8a6868f1f36403c9ab85a9042a171c13b85732b423d527a7c78f116a380e7018f4ea29f07ac789935722520854139414f84ea053c139514d9e264d5c8949149842a3372894cf9b20c622d4743878e9fcf418c2c0878f11693c4e8358fe71e25446e2a992a6a1cf3e247a3829f1c3d3f9e7cd8fe69e2748dc8358f9b0b8a428c0f78f12a1470854851457b8af6254a851c10d1e8e387ca87936b04ba5a6a835d08303d6403a7bdc9d905c624027b3d3a116813d5608692370d0a29e446880fb29a1386e70d8f7b1d363d9c7aa506581d209c27d8cfb10d5652c46fc4e498ed6487a616c4f718591c8e3918e5a96b737e47368ce116b63922391d02501b23b3c6e98723205541562b987fd0b3940fe767902f268640927d8ce2d2d163aba6bccd791f622d2a7f2c42b08193e862e1857328093e6e05e8573254602f42b982b50b8650127cbceed0865112e00a80ef08960f5a79dc86509da22c278fce4d1c160ec40d04d7f8436005a011cf1f0046009c6bf4f1f9bee00946b34f138e0202bcac747ab9e521eaa41ac8351e3e2ac2780d5f31aa13bc60f692ae9ddb0ee420845fda0de17f2761cef11f313a1e10a85809c5f48bc0c1817721c538a690c922e9b8f003ca0f4811902241526dece2905423e826c6cf9903ce3aba6bccd791166108c5b34d79884a10844584d2ba1463b3a680ce3f05123c4a5f4c3bd086516465f3859117d118362f3828b0c1a078a677cc6103291c8e2b18722817b331c05e452fa66e14ba037c06f00b9331e108805c992f0114ab442518e02463a05ec2432252094405e9521198d09461218250958f12345d0845c84a3325c12886c99e0236d41aa4251992e33bc05e839d0d924d5c122821503d64a9c563911b0fd20bac381825099df02f41ce8c970d92331e10a85812a4d1b262e285c30e0207bc95380af2d6a1b2478a84fd0fd1325e05e839d08660eb2616c4e1185930ce7cd846697c31f0c4b64ba1aac2125a5a4cf0716912d3eb398eed041a3402597c16302ce38ba47dc1c50a5521f697295d68f57419420f841b11b11de68c092b0817b090c05e46e99316214c12e896e8d2330cc5f0825d11f502f605e91291b6902f6348835501791a468948db5017a07ac17591290d221c0c32882290cce194c897864108562eec095821522d658bc1438b4f09ee276a348c0bd03d60bac89487030ca2199c32085d703d607b41148245042a58bc5d3869108be13ec2db86e88d231a44086904101ba04a2348cb570e6e2d1a2ebc42b079114de6fc81e71c75136643e90e711b6096446344538b6e10421a5c0210052334a05ec2bd0486091405e8453266a0d2c26c80cf082614dc10a8fe502a23dc226cc5c50b5250a41784453842a02f4a9085a9048608a422993190a321362229cf01069702f41a585d70a6e09140678413057a548410a8453048608540f582eb0ef24d847469225050d1366086858116ae13622ebc537057a090c05e8245019e104c1a585a9263254846e3851917763cea29bc24519de02f21f6c1ef2d750d2e2e285a903d607bc29b40bd869609141218229042a085c2eb91290b524c6421980bd08be2e9c1f6840f2ca610340959379217d02f615e80bc8baf0ad410a834b0b520914121822903f607bcb3b8ba7057a10cc9ab931921b602f422f8f971af241ac81f40bd974e16c45d088d5247610cc79d8b5701e2175c05e81151156231c743885086970f241a5840707890e4e59f825d16cd0d2e1e2839322e6441c348845f042a44a42d48245048608a498c82f10ca21ba42c0834b0d1d1ba66c68cc68d230f141c99089220e0ac489485a9048a090c98c8d830bae1a3e39b92368baf410428c4393878a16148b9839303f644a42d48245048608540f582eb0ca21ecc1e293570b8e156c1c78273050e117c1148cc70b02056c1a592b101aa1ba476191488697041c1a54393a25216a4122824327ae0b9c10a83928af7212412e89488727194415e93572632436c6c183c50826133c34783930a32416c39b8195037a57d42eb86e92c4215ec8f945d7abea2d5c597851b247614943d596211b7a1f7c2eb8d2b1fee325c34888b6a29342ec71d43938726061428c4dc797d62f945dc8dc71b15451e12e8b82a1cb026c7e5c0a3002d36d69ab826d1b6a540a5a4cb4b166e2d248728fcaa27b150c899d57301ba) (q (ReplayFast.packedGroup 6 0xcc41b8812b080e19048e687a322050dc60588fb128e90c161828371266a09a21b8d0672a4245941a390db0dfe47d2182d51f08ba4f5c17380cb03da4cd49cb81d706861bfc182822304420fb437385770c820dc483f837486e344ac1b8445daa4211749eb8e9b843208541a386ff07da44acb0b857706e30dc47924dd58a2a25aa5adce9b2a5a3b9a22ed521045211749eb82e7042e57240f68219042a0d1c1f68375861e0dd41dc8779825618ee320936286eb1944a8f938f08260af41ba800508a619fcb0980611912133c31d43758ca2104c1ba95fb00c2005cb0980ef099e10d4644863b96b643b49b594530c7511762bb93d703de086410a96bb068d0c7e22e84908633125c5b685d10ef10c4e18983191baa0c7a881ca351f7d41ce9e985b6a0a32d542dd8b589b9715dc6e550218d02400e38086c69a37346c55d4fffacd219b27fcc5750cca5afcb544f07ac120e6a724cf071c920c9483947858aee1e127e3d471155e1be4555408b8d7a022a7d3c68104613cde8108be4985f30bc2ed8f368cbb163c32e4591ac0248342c84f41864a2af273ed5351e823bbc1448e7c8adf15bc8014eb18096005a387cfa71f8e1c3c758430386061b9a7adc5750ff538867ad8f7f1c411c4638893ee9eab1524af54f258256114a78cca190836285a785d4c71fe53926aa68a00860f0c1c83243359c921f8a198c33106690cbe19789c5064a2b8a759c019279538967928ea6865f0c8c1978a0093cf3d544f34d2f87f2389205fc0bf05c12b267ff83b11a5d0cd619a8ac89bd33c2ca538eb2947b2ae451e82591589378e2c08d589bab2b6c18d89c29b7f585437186e523f612243634daba0d24b526accdab2725340e6818dbf1bd20fe46f14d039a063ffc1fd90509a070ffc1fe8ff886330c6418f4b6ba7da37524f3c9e709da2daa30acf010c2a440c76f46158c2a0a2c68183a91e311a1e6318a72898f4a7c89c82270d0e131a682cd051ab1440e1458f308aaf155caef4db997ba36e279cd1cf2a3d2c2e2ba92e29397272c5854ee789c230a2617cee71cea0a2479c44d38a4213b42694b65985e2d92466cc2f2206071c466498f910e16ec44546d78dae263a881cc2f16ca25d287ac6ef0a55394e1fc83e31ca5408e87a933e96a74b1c2334447802a111c7f64645a44619123a3c6bd21811a8e35182110e8d2d465a9894d16a250cc59c4d85821a00647d888328e8f1d1c1e44c33850e42147d84b23ab425a2219ac33523ed1d1e3a38dcd20451d1e7f386a31b9a361417386ff26c60f1432087471646225c619910296474d8c837864129a62b1c203808323211d1e7f386c31b0a1a8c9b1864129a60b9c6e6857b2236225c3a38b22a2371b0c3a38e8ca207225c2bd96e3106136169eb86a296cb073c6c24a55ab760f5a388cb6509e22c52351c05d05e21a8c38894d30d4a198c3328571078a169452a47119b9a43d435185710c5a0bc43518dcd0e22520a351c2f11fce1bfc35150c18d860192851d38d1585408e2b8875c9fcf37342e64f5795ca4e3457e4db59b6a3e6a7a5c08f1201375e9b8890487bf0f7c6eb4e9588ca3d5a686c2a11c3d08261048d0c9b9b090c6e6444b8a32112c9d14dcd9b9a15c474a85c30d4a1ac47a594d70dcd3d2e6e68e951e9615c4b5a862a9107220c552825d15013d2e74a8e331b993a569fe8dcc9a571994b13468f8d1e3a541008f4a985b16141e24aad9cb634ac7f18469204928e62c08fbe8a27144c59f439f873e2ab44dd4a35985a28d451c84df14613dee78484ac872b0e549114c13ab0e497c609469f880a1a7c413c7b1104d3d5627584f713c13c4eabf82d311692ab62768aac9d5b3dec45a4dcd9b9a0192752c201041a334a6e6cf9b0cd91c8e3918fb287bf37341ef4d1f9a3e47d48314e9baa5a28da269ca0909a6281a6bfc6bd2a0509ae1358d7e9cab3e0c6cf83fb1eb138ce30d86a50d6241b2045c5c30d6e5832027c08b009e4bea696cd2d24d9387692685fc8a5f4bd42974c2d89da30b270dc5212181192e3718e5486071b8c1814159818e05621c5c09723d90d6e1ad838a88e311c43254dff836a581234dc3270d352c2e58a8b0b09c627326f7caf1275e2c626d4c5fd1abe418a68fc5fd210a418a387c70f1a3d0c661978313063227ca6cdc107020a005a22ec199028e053422e4d159a2a0cbc1928aea9a2b27341918a0899bb07546ce4cd988a6277c9c54ac184220f2213cc2790dcd2afe44e8b1104ba2baa153c89d04ba2c42032c2a7049a0194153857a8e8f4214143406580ca1d1c55f9067050d2afe83195d9042520ce4968abd15862ad48b38832863f0c4c594831f15710be638084fd05f12ade00c8abc8e8f0a9c7d8857a8a1700641fa40658a160194019874680cb0a9c55b806505e2014a55bc50b054e2adc39b857a956f1c94a9c81eb04e916b62d6841b083a227a2d6c89d083e2c422bdc01922e1142e153850b049a15ec00c828722e115eea9c81eb21090fd655b8abf157a2b041fa8ab48a1715ec175857b054e17340ce850b0bfa345c15380190b5915ee15381eb04990a9e7cd857b19ba41ac66c82a7246e4d5c1368213042e59d403395a323660414b0d95f499bb336415393572292418a66cc2a726ae09b42bd906b19b209144cb81d50bfa067481185092cea116c70e95f499b3) (ReplayFast.packedGroup 6 0x2b49e749d38b9a093c28689d32c1e074c63080ca93a7093c4e8d38f139f052402e424f8ae6273c351824e939f2714a3185710cda17342198be900ca0cfc9c549cd83d6293a4e4c0192732042a4e3cbbd13ae1e5c81890a92add27161098052938700a42b58c40937f06744f384a0937b387c7388e6d134719b498d4915a57a0de247fc1432245218e1df92ce8f9b1afc81147a5ac6244b23bcc5ff0cd9128647f87790942270c0f58ea91386099c4e987cd139a0cc46c5426784ce12864d189cf04b2270a133c9c30ef21e944e88ee70f9a273437e84a108be1a340e5918d0fc61dac40981eb137e045c9d3925d058a17e4a2b9215003a157c2f380d704cd1e9677384a10dfe187cb0b89c90ef21e944df87f18c8653aa3d2c7cd139a1bf48c6938d2b6e1f8c3b587a5243d04de08b82c3026d1de63e68eaa89431f344e689c709421de43e689cd139e1be49ed87e30e66270c12c89a30f9a27340f589bf122a045c09b89bc89431f344e78eab138609644d187f103d612823f8c9c31dce1f344e681cb139e1be429589c304b2268c37f87e30ed607ac4df811725224d147a889c88fab046491e47cd8faa27443e6921310c51f563ea89c5139e270c12e825910c646ec4d147d5939e163c4e786f3138609644d181eb104226fa3e6cef3139d06ae31b8675086e4a343e687cf0faa1fc40d591149de709744e14ee785aa26f2755c9cd0836273a753c5a7264d3a6e031805c9bab475c8784dbf80ba034a6ded0e927a136d605e85cc9b5756cc05e447d88fa4b1a647cc8f15d9315e82c8c57293e3fd266cc07700a533062038c3098af0fec1fc8dde969349bc660459f89f6110c2cf85350dca51ba57ac6e7055e58ba51cc02503c92256351922e90032bdc44a842715e91c3e1cb84ae861b02ac127d463086505c61278800815b05c40678247015a05c475c80331ae63aaa0b8c247061a4cd49eb82471ae602b40b8830d05ce1c3ca9c90850e1e17349c78981a28234f2387c0bd069216a47d085c6861b031c62b913c82e3091c0b89335048e02b49eb81710486576cb6285cd0d72585c90c8413057a032c0eb842d073600646d54171831a44f2056c0ad0e1e3ae2056c70f27ae091c05680cf021a0c346df830d0066150c06f8d5f01120f2493980f1057a28e42678981075a16040b88b491f9a48ec4c18bc11216286251cc10d1742150a186cd7300663eba056c70f019e4f5c3878247021a49cc24395fb2c26038c01b810901be132451a8d5f1ae602b4120830d14711c3e3878cd926692b8600c8ae09b0b064468dd5fb2c25336638781d3048e315e0198dff012e429483080168e1f091c9eb8cd918ae346c216810d2bf636fc198870f2a4e2bec7e1470fa432043405880e3006e121c1be81091abe5a5c2a4966b146a0e6c3e3870e9a37091c9eb8cd9021a48641a683430dfe1a04b0b912b085a3c1c2294cd9848e44f412493d7048e3a6c0864c57a27a57221fac3f512a2072459f4bd7822e06fc37994729647141c366445d95fe163c5804305860a11724f3c9e724f258ea4f3ce2d1b5e058c7df4981a282277c28a4833838606fc4a4478587ce3f623bcc7791389126e4c1841b13010e9e20b849a848f091c1d380ce8ef310844e743a7874e091c75c444b878e42da1d3c247074e4f5c173877908964d2c11a86ff2a0e07bc3c2953904ea450490e47a39b7a3a9a3bcd3d705ce4064225824724fe00d41e483ad1912346a225c3a704824f5cafd86ff29a641b411843a78896470c1d382470bf60cc42e682351f9a0eb41e48493177a2f9a225c3a720ce091c93991c3057a08542c082451f9a3ec44f38b411ffa2d9a1d3c3a70f46091c39b82bd2a0e07ac17592732bf60c3411a844a874f1e8c12391dd0132541ca8b81eb0e6e0af417592732bf6279c18685811f7e0e9c225c3ad07922d221d3c519074e11e43bc83c6874f0c342c089e706fa2d242a583a71f7e112c75847a384820d323bcc0ef1d61128600c89cf13a226fc47f8bf11399117657b841b15e90dc662b80bc869315cc05e4305882a105c58842478ef20ab4182837108ba1de4250824705d6104c15e85cd2a721bfc1a481d3164636123bcc77905ce4f5a3bcc37108ba0c14175842d0b9a1de466c44a1860a5b1422ec305017a36d47d093d687eb072c0e8894886eb32241fa437186ea0c141b885a9267207ac1238413266a0d0c2e682bd05fe3bcc644801910650dd60f6830506e207ac2e680c72a72406c041926b17ea08ac92382eb269644b21b8c24306090d26156901a848f0c1412383492bb654e42e681d703d659d480d82eb0e6e1ee44038d3f177a2ada1a4c43103ae02f486180ca848f0c1412385cd0d722f5a123c1d7048e032a183c58f1bb90c162178305018e0d241b893d705ce57ec118842d060e012c095807f16f20cc405680352a4e2d5c2508afb04be2d1a183c0c7060e33621b8c349060a031c050809f01324f5c17383711d6249bcb36954286e30c1c11495fb04621cdc4f380b106e216044ef8dd4860f0c1c832864520c23d121a4c305018e10b41ba8349009604ac5bc834d0c764f5a1a4c375060a031c9eb82e72bf607b422e834d27fe0d249fd845324de132222ed5fb26c6584c32081931a324d2c094822a86eb0904182d5c9060a09249c793872a3e4f5c21695fb0462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2407589451ff503ae53282430b520cdc2e383491d3219b4af7935700de0174034806301922d44208812b01d6129c32693891d76273ca05858115f23d3a19bca650b8a090c74c85a91d8e5014773806f00c64b8c6d586b716a210449b9833696a303240318069009a104c04387171a4218bc83185d1211e460493780dd210650345a846b78192018c03485a90dc61adc0758411010e16dc042862f24de044a075c0c900d201bc0958eed27124fe425680eb29c93bb610b85d09dcf3a644a28ec794ca17142d4909f00ba3b1c1788f1c9d8f0bc453282431d3208548078a6714ca090c7a38a65097a0c22532c07d0eb90ce619c8a8914ca0c944dd4ec18692171a74cc5710eba15c42d48e9927fa3aae35286b11d53067c3734e998ae2394e2d48e330b8d3946a448f709c87040420641378e6604da3c5d5470f162fea71acd732d39382686180bc97fb2ff437a86f7177d2ff65fe86fd178537fe15090009b0f161420745c99b9a17226a4d2f10976155422d8d3f9faa49ba46dc0cf11b534f6062830c99ff43ec42a4073806201ca630d25922a248441c047ef8056158c00c82011a8e47c43f74c4183f60172619c02d1b0d2fe68048d49075240ea5fbc3eb1ca12e665cc84f709d6285a5ccd5f717fd2dfeab492f700822db2023d2f5008e2db2563cab92276428a527d403163129268fd911093cf122c7ad49d78ac60064aac8f20937f2d141a089d888b3191422c499b890a4f824c6c4cf20fa2a924a7c12b08212516056821291eb02b417847c980de02b23bdc1bf038624ca38bc08719fd1c262fe88b48cab1954a4d89a48cab03dc94242af8dc60abcb44459d888613ec94f458b891a1ff424844e59e1212a2268c47322f1080e10182951d8d01ce02283bb00e5068e2b195f9034511d600c85e115ed0fd690c800b1bfe060487143659aa23fdc1d7904c86730ce4199832d14ad0ce64d2832713550cde78a8f0685e719dc190910c84d74be400a941281ff12f404d84551eb23e1c1fc83e316fd026e25e83410136420c37f80ff1749046e59491b5167903fe04d9083058203b630b861d254d026e25e8455068203b428695fd23f6187c80781f101fe028c04d86cf202a4e9400b40ff868212f428691fb08aa167483a8107057609ac78140eda75211dc874899b201e12f422a80ff01da1c2408d809b211e13941b5898505e6568c0a38b6d037640e40c0836485e70f241e2840716da086e4a29046823712f42c540ed897a0d04268847706824b1c179811b28ee40c4076845904363ac491142f388aa45841799620823722d422a84bd258e03fc23b90e913360b6c1a08657066e046c7e28e2d1f860ff45b8846f07c636bc7df92f11f550cde7d18ee305e71414ab790d5281d046e32a86570ac243a41fa843504521a340ad81e30ea23d9c3bd8337067213945ea82f305c61f8c81887cf0f92435423a894f023642e207fc4bd08aa0d047cc870901fe4b1c71d8291116a3c2c7b34709868212f4268c0a3049103fe8468455097a3fd4ad883411f323fcc23b90e91336056c07f914b09a20a3c7858b6288ef263423b94b5299511de45a82e3167103fe7f58f9913360b6c114868d1d7a0a3c0f183f5116a1d4c3a886f50cae1cac3bd84770672009c06c82e301fd12f61a090e90e121c5c47a84bd0866074c050814900c648249c3850d18c112f689a87170e1255ec89a90e90e1226fc38b8455017a170c2e28341138e00bc0ce84bd22ee3c4a4e3c04300e526fe20991350f5523d602e8717848a115405e82130e2d12f637f84bd2d0d1c5e87487092a42115438b84331d811c5e38490e92a4210cc3d58455017a022c7ba83ad2a191c266e6806f2a42373222ac34108aa271c6e680a111ea1c248fe87172b664e3a47ac455138e3734050859d25a6548222ac58b08aa15d485b89d7137e11fc84683b911e9275e22a858b0aea26fc30d90b713ae0f1c953805c93af11542ba858b137e11fc84685b70b1602848748f9688ab0d041248341139a275c87c95fd0d9a43148f1818f014243a4346815b08aa4c7c84b44559f62115468b903e93af43e41a095fd137e152c87e8eed23c5274e8ae93dc938f271c8d849cd8dc62e624e4cdcd0491270e7c48f591efa270c70f49c7a18641524dfc0a30701225672187a28d7315a452446ad8d02506a30ad62d1ca638f41f38e34894b38241f18e0489470bac0f882f0849f2fdc3624155a1424d7203ec573049e0554351807d0ae215342519219112a0934694857b03d60bac8428615025619049b1834d1865128e2e685710ae6093c0aa86a30af63224219870128ca271c44b415582aa15c474c415583d605521eac019137d05561278cd9085615c4336824f00fa15cc2a685cd2182019435686b909460f1422983d5094a568c033806d174207640aa44a5849e0932251cbe9071e273402941558d5a15340aa96970996348469f84a517e9093e12780830ae202b417882e90c865aba127ccc7010715c433689c880fb173403e89d3049e074c251819d0106065a251c07d049e274412789d300fa074c0cd833f0a9a15cc2b88d3d22723f748d481bb091a2b1c251841080fb274c12785710b9a031404e8097138a275c03e8bf920de4d8c06280ad1f7a08aa4ebc24f0b9a274caa7926a93a7093c2b8854913a605f4062822b138a) (ReplayFast.packedGroup 6 0x3b458f8a03286d2c7e56080ed27ad2b0666380ac940707bc18782150d6e543c513806f158239245238477175a03142c784171eed1ade0e9952101421adc677497d8106280c0f5897d03a6548405086b7226a08540348cc7037619b42098cc700de419438c92cf042e17440958b872a962c7a5c3c22f15ca233c703894c963f554479b4ae585aa0b2458f497d83de280c4be8cc715820cdc8e0810d1c5a3f7c7e696d0958301bc07696b70c7a4a9ca8d8b4d0aed25f65018083128a03b44be91c1148d25f64a280ed0426199433185ff013e47444be842d158125f612086e72a4e19cc5a3897d23161a6c5f54a03810611dc57281d31fd6028435b91350e3207ac07f82cf0826133ca298b8714052b9657280829407280c4c44ae583d60bac23b810b03d60bac572810d08ee4a9c70f8e9d2d020a842f88f88970f18a40f582eb03ae11dc0f68ae5009203a410b91cf0c5e5722572c94d116a4ad458f4a03970e4ad4608482b8dda20aa38cd6db005e00cc065416b96aa37d460a408382d6020c501810d26d61c6400c8ae508ee2f2459c896f00de2ebc10a91bb17262f1c18d9536975f11dc53e82f119ae07fc6f6471992de2f245e584771772163c5eb8b7503d629f4178805d1f5d020e0b5801915ca2f2c23b8bc916725484037805d17723fac041858f0c522f343028f9082d705ac00c8ae482d72f2459c896f24262f1c37c816b08261c645dc93db0fc21ffc7b68a03014254840e98215009a01740318069139e2e4c04196db2aae06ec5e68baf099e045433b948d224a0a6438f4f6d92de2f2437c93db0fc61ccc9dd8b750fee07ac53e47f780b20b6409c471982d6104c5e48bc712de072c59c806f2a42280c27696330fc21cec38c849f863654ba0b5cbc9178e1be489a8a03021a4dac24f806f019e022420d816b02821c6610a8b92893f2f1c5dc84211cb505560e581190c6e1bcc24f91e5007a046431b81cb093e1bcc3fb95b723ca00740aa87188b6716cca25483d851220f2700c6cd1eda1b12024c0491c025a0c7384e0185163802811c2ad06011d163a284432ba140866e690c29ea311bc7a84e119282163c49f4e0784fa0a547088e050742381a80dc27d052a3842806c27d052a38126dcc2971ce1117622e8af297bb2904a298a4a8e6b4a443b687d10e6a472c1d491ae933b07244ce45c99b722f7453d45a98b520cdc2e45009837e513a7fec00d002a3bc27fdc3412bf93faea90913500d205241759389042e423a7ecc2e32a893f560a082fb8f061dfc3b5877105f60aaa7e5c6a904a93f1603780ea9f7b3b143664e2f9c5e57127dbc1d50a1245649008fcb03393ebe02c8cd69f57185c30e8fa3ab960ba27d0c0f709de0ccc986905701763eda7ccc60726b529ae07b8325299a39149c681a7009a104c535816893a7163c4e94f8d821a396a7bec6ff0c3e585a7bdc2e725353396a3c8ce48ab315c42f893530ab21a9435891448997101c83440ef81de132ca074f71866e47aa673c28319cd1a2e34586289eb704acb358eb09ea311b473848db8826178446d4f4f9002508c44f432f865e2aec59b832913b53d16147827b052237aa790ce8706613c0e19e90209d3f3e641fe8fc29c63597c74e4de5aa22562c1244dd78cae39c21b8c3712b02375a6b7c31b117d191e32384a09a7f1a9c359914497b73b5c4fc499b8be2266a330c47f0cc1191e3238e311ae2059c73a471bacfa44e218cc18901024bc46a485550631035e23980d68c8f191c0b281611bc9191e6d981631f91179e5ed8a908ad754f4323846f2091035e2b580d70bce1c6a631c06f00e109ae25d826a965f35bc7398019165e128247dc7e711f5208e0a08c6307fe05a22bcc559015e1694365443d8fe6208a1e7cddd07ee00ec815840720190e16ad4847907020034007919a807740741f5803b1bb904460c7913325ad00ee80e83e31fe640741ee803b2055036603f81931f5d016e899905c80773c0c01a803b022239b201dcedf1e060064975904d0fae1d2c850803b207611e48f19261218a0e741dc8d4d201a00f41c484991a7e44fa01dcedf203a10fc23583cf0bca0364150802703b60d743eb8e9f0e9615e43dd8707087a00ec24c8385201a0ee41cd4007a59a001c02d4f03a03a0f9c8224ef3818a0efc5bf4111890e063c89981109ddb03141df83f5245d10fe15085650bca11ac9a8843e91ff49949334875890e04321c5c1d30715137626e88fe888f003c22345278e0221d2273c4e70a4d1d66062875896cb0b9c02e409b857a026a387c6490e1d2336466852116c93b9e00796d299f333e40554b7983a62de2306c56d0c193b1e16890809d7740f436647958f2a4d7a71cc5711c7136aeabd82129a5b5474b094d219fde2cda5a8c61f2c252be60eb84fb2c0d291e19b8248810743a404148758cfe55b2041c0a10682020a35bc149271d020e04182488a4f072c2934451948e1284047887486e306fc0e081c3109d0cde0418337048a552a19bc0830b9a299490d40eb815a0ba2041ce990b5203ac19b806f01060dc433684510b8e5024253c1eb00b9114612294fd0b52171402e91dd008601bc95392af0e3a11447bd4083866e331c041875c866f03ac19b85cd1d32541c0679517128a27149358d2d0d020bc437f8f8c866f091406740eb9d3216a453283370b8e)) (q (ReplayFast.packedGroup 6 0xffc655835f18ca332c63940259932219c23689a30e5a32f420381b1004a18440d281b907fe32dc28f851b0a0229c20dcccaf095612a416881b90dca13241af8c68834b101c2e081a48c23147c5a68005196627bc61f45c1a4c61b8c2cf41a5807e149c4d1851f085e06942e088ef0b7623b22e0c51f011e28bc2dd8a2c834b13fc0ea8ee92115009628e851f0a36009460c842f183623a42de85bb011e2c1460f84551451009620381a5004a147420381a507fe022421785c106be12ac0dc898710ae4fa4047890c8b8314746588c792ca2265442b87c504b61842012ccaf0bca59443e28755095612a40db86e30c9214d41af82d118ba00943e0933318be07ec9e742d1aca21f143aa8ccb18ed06c63d0879d0eaa4274b2883ff0f7e32c4665835f18cd0696258851d0a362fcc5c688411856264c2e08ca3034a1e843ce8755213a4cccb288c74834b0b440d281b10daa147c410928706a648ca538cc25147b16ec610486787d6268a236c72d197a117c23688672caa4384aff8c9a90cf268c396886707fa289e64c838507d632a2433c86708be001465749ef86a63282236ccbd0e5a11b422f96452bfe3262396c03f0e5a32ea4d1c03f19751cb643383b9077e328c3968cb890cf0ff464c47bf98e631e41c28c748e5b16d462147298476354a105c3fd197500fe01f8c9910ce082c1f28c548417082c654403f8ae600fc3ae420b995a169c01f807d0b9500fe65e8867041632b401f85a7080e1adcb14800d216246c439485730a8e0cdc51e872d25ca090c17c472d8a3e146c47580b718851ca665682290d6e15cc2a38c35080e313c28f81b3189631343eb874b21420d4c62c403f90ce315465686b71952082c65e8cad236258a42b9854707d21ca401f8c3f08f23112394c3e9036646c422f8729195e11e465b472980f608a428e96510f8a1efc39687550f5a0f4429e872918ba07fc51c472984521ca43eb824318dd082e65689ef13460f9465480bd190232e465e89a30416195c5138a5b880e328a4d1c243197a02f463f8c850526268c64e4a4587ca32a251ecf0924c5289e1d0900b070d287e1fd8cb693df219c62a49dda1960e1a3edc7530fb613e24c4c7031d0525f61d0838690cf006412283370a362afc12294631ee11fbe84e963c8713147c01e83a307111e1600c81ff03c91d262ed87ee8d6f10b46e6468b9a5e1e147fa421b84363fc2135c26b186119562e68a5d2d6d189e00c8a3c8b233a5c1fe8ea2888b140422942fd84e21d2413942df888a1a2a104cafb18a50776278905282e7219c6b788a881d3016c53c4083817a092202dc17303ba03a402e805b01064f9432a8209085a189c02e952105fa0b7c10c8337042a1adc4be84cf1db219fc2c889890dfe451469649898dfa364453589ee8b23077c2c88f8492fb514c488c2592a1d1ade17882e91f561bfc0ef94670cfe0c3c50f94528413017420696530b6e082433f81df05e1195610a805d27ca548420990f1081a594c12085b70cfe077c54b82f11a123b5c5d4462784b2303a17ec989129a24444844251899e09420b9c1dd01d20174a90805b01060bf4ae4808904b2262c5118c1702e62d5217ec08303ba03a402e952100b6561c12c82fc885326242148a2085fb262c5118c17181e2d5416f93910de2242c20982fc80b707740748083152a248437d805d2a4226bc35b8a932b92022402d8a9909ee242c52d405b80ba443ca9095c900b6022431389af152a1bec490865514b638b416a8169067a050453846b780ba548431389af1242072454a86fb083613b4b1987eb0f120d5c16a8a5a8c4f26bc1928a5a85fb022487841dd810603a400c8aff04b22912074c0830d6e03a400c8aff126e07bc0f5897d159e0cdc0ee82fd15e646ec57e8bf1160254742d7842d08190bf600c893728422c04b6186632979077600c81eb159e07bc49b8aff13ba077403791bb15fa2fc45808ff9042507762ba92cf03ba074c0eb82fd0c4d277600c81eb159e24dc57f8a2715e650845808ab7198e09544ee8dc12a4d2ade00c8aff03d60cdc4be94bc944f00640f58acf126e2bfc03791bb15fa2fc45808213160624dc2ff8255157a19cc9f7815e87172de499a40e98d6e020c1c58a2715ba03a4067806f0c4f006457f8afd15e607ac210897d271903a604186b7144e03a405681eb00322bfc4be8337280503a604186b7018607ac313806926ee331c03f862f01d225740248ab695bb189c513910f00d249fcb2b495d95ca257415f894c944f10bc1c58413144e07ac00c897d959e0b2449b46278716189c03791bb015a3ae4209897d144f00647ab497d8cda11da313c97d243a07b44be8627266a2de456e462783da07ac513897d03a60e2c0348cc70292031431390ff15bb04ac9c5462783a606ec2098627066e074c38c83451e7e1aec2678e8308ee4a0ca298acf126e2bf495a87b91601289e0e9871912fa0e2c0f59065243a280c0568e03156d280e0e98149018a33ba4bec9450442074c38c897d00d201bc0f6862f21fe03a4095801925d125f6034806f06f50e2e56e897d04420e2c4eec9dd06460cac5ac49dd96060c9c55e438b83a60e2c923933501d218ba4bec97d06523d024bec4a10646277235bc08312fa0c3c10a86b7144e2c7c50181eb1c3a277418a8b2c94070c3c10a86b7144e) (q (ReplayFast.packedGroup 6 0x3d411d409b8b3e1b8c04d40f5834a03d401081970906008465685a7040a15c402783690a3a147c98c8ea7017a130c35286b7080e38e478a823717da307436e9550846f008435f851f0a364a7c08981b5100e2d745c58bb11d222f420cbc021195a169c10281970d6e3a9a102c5710d62171a0cbc04f004208140cb85a70ae208dc3528f14832f147c28d819717dd08de17b8020840b169c010857126321c043528ea883730f4c8bb8cba834b00840278c5507fa069465d41978a3e146c1b58c0681eb013c62a802101ea34cc10540f5995a008483c8cdf01ea147428f820503724a7c0cb8bec8373008483c8cdf046e06e2102c0f5004232b483c8cdf046e081420384588477013c62a83fd07f632fa102c51d0a3e146c94f84070856081211bc0210a3a147c28d848909064a7c85f8c1908562fb207ac021195a013c1b48c5501ea287a102c4b1183106e62f89079228619340938407095d065e20384b081eb12244f2802f0995013e64c804f18aa32b40108575073a0de424292e3188632dc65c83e90752296c65440cd8a3a146c61588051851029604788f081371b843a2408d89fe05340ea8196809f3264656808d0042147428f851b0aea026c02784cf019a03d40528bf317de17b40a68855072e1042052c4cf1e7e00841dc80a481eb026c79f81d5032e053421580210aea147428f8bed06f259ecb2e90bc819b026c2678f3f0042147428f8407019a07540cb814d08562fb4b3d84aa819b101c04d84cf1e7e00842ba851d0a3e146c066837917e655dc5f740cd880e133c79f8021014b15d405284ab00c21982052c51f0a3610b461088eb04ba2f42027c08d195a026c01085750a3e146c65b8485210e218c1dc905b18ee02940dc83cb26ce2ddc07a842b184a013c51e8c6c809f023401085ff0db21b5428f851b009e3094187869d104e033207ac4e510824cea066c0cd0a3e146c51e8400809f315428f851b1a6a57c4255899111d62f44603883f184a03ec07a809104ae013c61085bb189106e6010851d0a3e146c0dc86c1235243a469a84ab183106e60dc842b0a1d06e6010814d23461332052c02123a6003c2428ebf0a0a4fc204dc0210aea31542a3809b0772029422f847f037230dc61e8c3f2c8600fa0dccc69194606c6168879d0fde32ba052cc55013631a41dc8c55036206e463b8ca318aa0b443d087551972029464541b998ee0ee40dc87a106a506e665c87550e52354c1148cbb0f9a00820d8c3b9004215d42a38c47187230f41c38d630f41029611b829b19e5026e0108575210e0de4b3d809b18d2058c65b409b8042421c2ba851d0a3e146c50b8a13142a17041cb84072d290236010809b18aa02340d88021014a326c62a840707d2324a0d8cc55004202942038021192612240d883eb193d06c66bf8020834b15c42c640a58772279a046c021011a4254648408d8042023404dd095192902360528c9d0afa0e1c85087f50136327c0dc808d1875026e0d280a5193a0e1c3ce87d90f421d5401085710362324c2d3809b1876172c1148d5318e106c601085710f361eb43d087550a3a01ec1e883e90a7a168464d87131a66173c6388c8518f608a4673409b8b4e00bc01085710a3a147c28d85cb25ca45dc05e868d0d4a1afc3588c9b18fe32140b384f908be06c4064809b26ed06c621990e91e2a284a0d2c0a50042069464981b100de06e464f8dcd1d4d06e664e83870f421d542ae8c71047628e41028cc718fd06c605283c4834b00841f583e9193e326c06dc5710d7a16a2052d095004100fe1c382d1188d00f62f480db088100961d089dd265900860128c55004232b465e8035007a00fc22f80a4807f00f46568021006a32f401f80a5a4c20dec1dc8c691972310c63b81b1194500fe01e8cad004200fc65e851d0a36029423c8cb918d232ec65b83e70d2632a40dc8c43018a30cc29781a518ed06e66568407194615f401f8cbb26ba0ea485087f501190696114815b0fb61f5a052c0a5197200f465e8c69260a32ba052c03d092232b40108ef3188500f665680211dda00f422f80a5188500f6656803d004200d4216837a814b32e4656803d004232f428e851f014a32bc2f281b90fba328a052c42d034900f665c8021195a3bb40528c43197a179401f851d0a3e157c0dc8cbb18ee328c0ed803d0afa0ea43ee835b08c6168c65b93b9195106e60108cad007e0ee4203835f195232dc1f38cba814b32b40108eed014a42840dc81a5073a0ee41c48361188d0e260108cad014a42840dc81a507720e741a9c2d10f6e3292168c51f2c7106e665680211dda00fc28f8c3f196a32cc1a98ca10772101c1af8ca707ce32c2052ccad00421d2c776803f197a310c65d8cb918ee16246a98c8b04520292010cc990372008465b41b9807e0fe465d4021993206e46568cbd05a2310c0108c6908da1924268878d21420e2452d4021988600843088649875e32e2308ccbd0f6a45ec65744a9804200a461b42d1837232b406282d1073a2dfa236c03f19760f8c6544319818a2dfa168c03f197632b40dc80c5005a32f418c8c6900521ed41f18caf05a232a218cc02d031e44cc08442d1863214ba0dcc02518a906c63cf8c50804b32b44d183fd134600945138cb707fe268a0d2c4812bfd009664c886708da268c3968cbd004a329cb2887c50eaa) (ReplayFast.packedGroup 6 0x1b3483781852d6e01920c2c1790d9a044c07f80d1012e43a40c2830d033a07b41024185803215ec0a382d282f305e49b3840c82f3141408980d1012e43a42298be90425051e7a78801084610945884113856a43a404b814701a212f40b382e70dfe044c2bd875d0ae61a8c21989c11c160cfcb174167803216b20a3c0d105ce1bfc0899363139a454c3208341067e064c282850d2c5e41fc1ba41138226051c99181131b0a051e9eb80d08227034404b81130d46051c0c18177249e06ec0b390df037602f4173906102521904b574167808248ba0a3c0d127ae0344173936320de1904286818502f24c4c64141138ae611543ae40d181a2025c12640d1868203fc25e932305e1025e0c781670c3e044c0e980d105d60bc404b81bb028e07c49fd4097831e059c30f80d105d6044c04b809d211d034606881130142031402980c50425059e19b816701a2044c04b809d0d9a01ac0cb80c5211e03aa0cbc11301a203140508053022603440628944831f0cdc0c780d10226025c04e81670d9a01ac05081d30e32423c4af9065082643a464480190d9a0c3c56390912c25063e0b381d312be044c04b809d031e423c0dd806b028e481c8fd8517202a07dcb6184a2831f044c050816703a6257c0c786ff032e05ec8fd8d96832f034408981d302ce028438c80c503321aa412a89c4831f02748e88b711eaa0bac8418d9921fa41c42f6810b10a9059e0688113012e027406280a103a6056c0c9818f0a0a14345b685d1211e56ac0b38337032e5a3492394770a15065e34680eb139a5adc84190e71385059e06291e325d63f144e2411381a2074c0b381130a1a4984065411383a6032c068805d00c601a40b395b300de074c4e795570226454c9b1805d00de1ff466391c70215059e99a8167032e064428680d1140601720cbc1d3032e27440cd419786820cfc19b91391019059e167816700de4cd20b3c50d0a0a074c065805d00d2018c6ce834112fe03d400a86af0d761b04361801905721e94325845d237903d62e88f2481a3074c07a80d08227279c9a692ce81eb074c6df80d327b2059c0bd819300c6025c04e81d30c5e43fc937840d022603d20b3c063012e02740e98fbb029243fc8db840d0a0a03d687e840f0aa24bba052d53d0ad63d44735404f809e07ac027811101ea06fc15e801905e20584a7c84e90a4a53bc0528119294a1f8c5738af10e66077c3fb946115c5058600c8161149504460f58626819b006449f893304b207ac48b404f857a006402780cd02220064545411180320af402780cd02220586588825915d5044600c94f9022e2b5412c8aca809f0af400c80f5009e53e408b8ab529de2b2a027c019113a2b4c00c8b1101f2117c0ad810d1586013c5898d151c5a331c1a68343048e1a0412a40f5803224f427482bd003224fc37c919f0fd61e2449694e71265033648b8a4b2b8628fa052c01903d6290448b94431495013e3798f98807b00f45ff8a1709ea2f9201ed61f1b6e2faa010c68b0435000e0018ca3195a033407a804f004202940888cb9190231dc657820318d200f465783af08c25b82088c021014a058465b847b0221058605283e1080e32a2066c0a5195a03d40278021197231dc0b08caf019a31a40b384610079059e1d796e082c3013c010816702c231a20b3c02102ce117c2378cb7022304441f191e91975059eb3882890bf631f207acc43014a013c65680031946101c0b38ca8814b008464c857501490336234963f06b10296001804f194632b401f8c98804b0314012403f877242da012c3bd192d000e0018caf195a00842f780f5032e069401284cf268204441f18cba804b009407a84a9014a0e0c834803f21421e3465c856106de033463441a5804a03d425480a5070641a401f90a10f1a117c1b785611971065e0108161009d0096012804f005a000c0108caf259231a2012c0f50006013c6578cad1972009422f846f0222059e1f187591975058601992c88223013c65b8d49195103d664c80a5804215d4001804f20be11fc6574003809e008421a800325d615d46568cb7212a42dc6348547073a11940d88c42800732640278021000611a42308cad18d200f60888cb68007000c3c690a10149000e28e851f01ea58f401e843b0872000c29f836f073a0e8c0278cad18d2310c63e8033218e0fd4b4e40f58f7a1e64052c97d1971013e02780f502ce328c0528c6908d2009465c40a5804232b40cb8161014a14b45a48cae82cf32b4203819682c332dc02783fb18a903362378cb6814b013c28e851b02c202945f9836b0a3a146c0b08c0b0a3a146c0b080a517e6013c62a83fb019a059c10540a58a3a146c11b8161146232b462a842d01490336656851d0a360584203851f1832008465b847b108203320b3c161046e008466881a482c3315402783fd02c200840dc819682c3006411b8cad009e008428d8167085a058450b84a1034a08ec1b583d3144238cc98c416182c2013c62a802107f6069411d8c8d07a606b20b3c237195a315428d84331e1e373411d416181ea31540b0816718d508de168823b195a03d41688021033a1afc11b8433059f274416742d18042082c35e8571009e31541f292e51951082e027820b18a908de2168fe6840b48bc10941a5809e31541f283fb195503d607a8197809e291462a40f5834a)))) (q (q (ReplayFast.packedGroup 6 0x128e19b8f86841b3dd42ec806f00a60284687810b041a0fcc7c19185153a387a01fc06f00a602847c28d0f021602c41ba84311f0e176c10689b7155213b47c18473007e46147b296c71c3d11ce1e28f5907c611be2038f6a803701bc6cf801b07923d641ba83fd1f0d006e6cf8f851baa01bc687801b01620dd41dc8f8726623d92236c05b0dd111a67108f7f1d29118e02d95f488c35a6c9b5825d0785117612493bd0939107620e8c0e869700ac1a540298052009c678445982962b8204dc4fb013511069fb94d8887300445b7442183961bd429587e30f9e4a843998637235e0ea49d644018dfe44aa1fdc2a1040a3e220f4c1311f05076e2a692e280a30fdc6ee401da7621b9a000c1db003a07a43a587530e0e1cac028800087eb0a7c6fe43e1855a40621ead2e30a924bba1e8ccf707623b6a1d1ce1b0a550e86008810c872f0e241dc810108210e56b6782f0823f047c79c4389866e37321c3cbbd00b50dd619b8dcd14c90dbe1b78dcd06ea1a8c0808fe486eb0dd4336836f1b9a0e1c380835f14ca14c21bac36f1b9a0e1c5328374870f0dbc7f343758e021af4298436f80de180421883c916ee10321afc7471fcd0c7e01a80ab014e4084a88430b92a616ec4ab424d9ace38dc1fe8e5e846b00c44e341718d621b9a0b0c3251c2d02a602e805305e2093402e8053057a0cdc0588019046a032c99a80cf03ae12842098161009e016c27680a90dfe4c5430f86c7061e2dac5ee40a9849a017411a80cb037a006499a84a103ae058427680cf082648ec1c687eb0f120c2c05483b900a60af419b80b116d646540b88a4114a2495c5c240a9849a02c402e8235019e104c06581d700a6006499a84a1009e016c15e831f2112190cb0a8b6b01510c7e11a824d00ba3acc00c93350942032c0eb816109da02c4067841300a6013c02d833708a62dac4b58d550a0205c2185c24d00ba08d4067842d049a017406783371d6633048344235849a0174029830b26ca15442a585552d7e4f3c1b780c706be08ac0638035007e4c94b15823520be4f34030831e86df093402e836e8617093402e830b06df3ae411a836e8617093402e8053061609540638375046a495415880ea86eb0934063805d00a60c2c12a835f86be10b4759435f80ba014c03f90692112441c1af8c8902210c2e126805d00a657ec340868906160dd411582b105d10dd6126805d00a602c400c8eb9221e272c1b792eb1ff216144b5436f80ba00641d683c9279502a605495bc86c31084a2842f79d4a3392169c2d305ee241a1afc033214a3ac21adc53312560b8c5444353a04a40bc2358e5a867f0464a35430d8d4e1acc37343099682501c4a942ff81c2202217bc0f901fa252a169c0f901f6276a077c0ef1b820952168cd3f234501ae08681d30e31010697a804100d50b3e01a91d10cd90ace1dc91e2854f1b943208f06849f09241ea42479bf211cc771423b890e122c3624237868e45941a642278dce1a0c97c4225803209240ce864684371a4c35c420b803e336a102c2951b7105ce10181f12a1e096c12c81728407085412641f7842a15ea0f8c30903e226ac18d8a6c83e30c944d441b984aa419a0d8c0f72b3506ae175940881ff17c417f8273056e03ba04bc913120a0b5c4804011812e03fc008824c81a3004402e80ff00a6004406885710d6203fc17482f12d62172a008c01101a21a9435886e70ae217ac0f783628007000c0d541ad80061c5205ac0030169063600186de81df1ad435486e68023025c07f8019002243a40c681ad0b5a43a404b80ff01de034430f8aef28e200649cc857b0c4623342ff91930a564e343f18311102617e40d8825d15be2c2456a8223072906c6068861f0c4603fc04b8899111e2244093822322ae1fb20d6c0d10022187c07f8019012e2bbc2bd90e915d6224c5768933084e4f8c0d2c1eb1595063606880110c3e03fc00c9399012e2bbc2ff90e9028e34a40c68aeb15da274c499418d81fe025c69490e90032051c06880110c3e2bbc9cc85ff01de46343f188130cba17e40f58ad481df00641534011834a03fc06885ff012e43a40d68019002203bc0c6830f0d6a1b9c0c78631009a4e6446688970af62bbca38934915d6224c5768933084e51720c6c01901fe00449cc80d116e206b40d2819d03d60bac9b292470be2042c31540ef81fe03445b886a90d024d940ce401181a2187400880af83de02ba008c1a50dfe1ab4068861d01fe025c37382552c621b2c0cf8641042658bc02180ef005a0042077c1ad034a03fc068818d0362481c89c822501de53920d8c1a50062315a0d6c1ad01a20844a1b861d0cc607bc88841ad81fe03440f78fdd262606940f59079248e06b437f861d27863adc52441ad96e2089a0d2c1a5012e43a49b38c311f2e447a0d2c0d10d661a9c37380ff012e5a8c0c7c21304aa0aca0c6cd350d823cfa07fc0ff056a034430e96bf07da3eaa0c2d42d125905e61df821282275a7480a40d1822607ac0684113822603fc04b90e9030a0cfcb0e81790226063c0c681978dfe093a0c6c18f030a0cfc08980ff02f203448418197031a1274928938a832f420c0c2833f022603fc0cb827104e600542aa8226832f044c07f8097009215ea0c7c185022603fc0688bf503de063ca9c864f14ca46820c7c1130cd906160898179012e) (q (ReplayFast.packedGroup 6 0xa4432e4319803202a40f58acd06323cb45684319803202a40f58acd23762b4c4978acb03924c8456a80b103f618dc0aa84130bc23ae4a2393f485a7006456a806f198e2b342c78f8e852702a40f58019288e00640088ad9064e2ad2148c5ff015a0002133cacb04ba2b52122d0830001083600c8dee83471694760417d828248a20a9c5af098105262ba814880e701cc0a8c3bf10d901ce971854b00e6054477680c52ad24bdc864815307ae265c219415182a2068c7df8fc307fe36ba0a8d2e30aea05f40a84073841a590401892e30a96103c02283d5002e1744039840d0186482c87e420da5c615d40a8820d02fb121c663817c841b068c1068fbf07e63f0a106cfb91f6a0ffc6d641a3aba656cc7d9806f1b9a0dbc0b34151998e2d341dd83bf073a00c47e08fa50afa3ecc1c0857514ce3abc7e0815113ad062645a895316823b945af417d8f1e19b438441719c5a55f414a827f1d01054e0228410829301bc971407598c601d2096c6a502e102460478091094104a6169950a82232374600825d1785042e086959c81e752aca6f40b98032331c05c833700de0134182810b025203340798ab9231a1f8c399899d02222ad2079c1cb00ba018c034804d025a2bb437c94510fc61f84399873b01e6004413384ed027203dc24f871f15b60454081815327120a3c9e340f383962bb4a2887e10ffe1be40268af1278a16eca3d84a1029203cc0be87790d4105f60268291051e1c7c08a93891da903ce0798f78825b017402682d50dfa39148f2938d09420454193801102924e2452740cd925a24cc8c687eb0f1204b400884a1297e0332096c93312860c9c73280cd819a24ba094ccc701720cdc5618aeb127a0b5458886fb00de0c1402e804d1c8a12840088149162a442c1938f791d0a04549c4410b998e4e640004103834e04b49ac40f3809a4794882811501ee4e240a484a081cf2e0c20d8b808173552c05c805d00d249fcaa540b9818a0d9a04ac8f5000101ee31494951ce101c63d9866c807f0a4c1488e708003042c0008d0f007e151c029ce9d007e3d647c280531f0e1d2405c4053807e0dd40008d0f007e006c69e8d9f1eb2006c08585cb0b4e43ba01fc03f00e23d6201fc10b0002343c97180190036014c01f85ad1ee9014e1b78f87007e3dd400d80011a1e0f740298c331ed501c61b4803f1eea006c0008d0f07b20fc46198d9e807f0004687806f1f0a3dd400d810b007e11d200dc0011a1e042c03892e300de006a038c10b1eb201c46cf94c31caa0f947b585a700363a4c52340719eb23a740008d0f00e23e1c03d80c500ba030c0318099239e3e148688fbb24de4484b70407b80f600046878dcd25ed01ee050801a80e3000468785b12b4a031400d40539f0e367c0008d0f02160fdca6185471ee900fe86892e31eb1006e00d80011a1e042c01f8f590a8e00c41c092e31eea49641068f8707ee0f746cf87431ed500fe00d810b06d200fc7c382451b3e39541f883e51eea3dac29692e523aa16da01fc3690002343c2d883f92b4a530c7c1842b0631006e0008d0f0216006c2a38be908663e147ac9551041a15847c394c307c60fe40168f6b1f06020429793b9032605f40c48b6d02b6387c7a390e30ba2423c094969101ce035477b9121050a348a00dcf751e521eac10695a50002343c085803107020eec00d840b0002343c1dd8f65006208347c38f851eea08a43a18081007e019c02e403f8bb200046878d9b00e2387c0fd81a31d39006e0008d0f0062042c01f801b06f900fe6cf8f7501763e142f080190002343c018810b113e0df47ba820d007d00067c2809500a63e1c02680f30002025403d80531f0e013423940f3809a084a04ac0531f0e3dd4026807b078e0f2400d80950452042c74e801f07ee354c6cf8753006a1cac1ee8f6b01021d0c8c18eb102b61b3c22f83f301aa387c7c1810325d6064c533407b80a63e1c085807b1eea0fdc6cf83ef216e3d6203dc0950452014c7c3804d1d3a3c746a9807b1eb249d405cc3e3017101ee0298f87021642dc6cf83eb00f63daa05cc46f1ec9025602689c480a7013404a8f7500a602e407983c90202556a079c0951eea013402995bf08e902e6029804d012a56fc7ba847500360f24b2096ac80a7014c04a8f7501720224106804d2b7e236a04ac5b1009a042c04a89c5041a42dc6cf821301e5025602689c51eb23a741148d530e96428404a8f6b080e4d747b2409587ca014e1228d9e80033e1400080530452343c74e8d530e9a426404a83b92a623d9204ac10b216e0252079cf850002014c1148d0f1f0e08340798e9d1ed6101c6a9911d1ec9083600d8dcc81e73a7478e810b1f0e0fa47c191851c3e000452983fb14b102566cf809507d63daa04acd0f1f0a367c03dc4070b6a3d9201fc3f71f0d000601f820d0946367c1ce80530452343c7c295bf07523d942038f6b06ba01ec2548f890abe12ac7c381b323622dac5938e9d1c3e117c42283fb000203cc04a44ab9f0a56fc68783a91eca101c7b584a3219912a601f84a31b3e56fc6878f8507523d942038f6b073a421c1f48f82807f00fc68744a39a1e128c01fc03f1eb1128e1ce810b216d08361ce810b041a42dc6cf420d8112033c6878f8507523d942038f6b07d6128a01fc3af1f09006ea78801b00de3e1401f83c9041a) (ReplayFast.packedGroup 6 0x3c740278033003200dc22f8219066a3b1467a8d7703ce164218cc5af1fd103be1b382eb06320d9c0278037006608541c0810d26c202f4041857701de0d1a1c0c00b009e00bc1b380370066020c09b8eb7071e0f121bac2cd19d602dc6c482811ae90d9e18c835d805e084a19ac04f006608541248037001a002c1a38d9b08b90c6617482c1060b00dc0294137809e00bc1829521026d0c160f5804f005e5484006800b1b36013c01b803309b20c1404180bd277a20343908407005e00dc834430589b200bc01b9069009e04ac10a94d4826f013c09b82e90582006a09bc037006604dc182819106321c82182c04f005e00dc0198083042504de008800d0016366c027802f006e00cc10982bd01064ef4175830f02ee060c18281bb022a235494b88cd066a04dc42888d911be1f0c4554335978a2efc5f08b36826f1e2c12e878317062d2c4c1813717f50c66027802f006e02f410943058322013c01780370066084c05e84cb101903be10c83ec809f01ac01780a904260ad4054802f04260b9c15e8019009e041c250845f03f600dc078827901de0cc41a695271b1903beb0a82670c62402408b9418809f0e840358897009e2bbc2bd8037006618a42e6860701dd013e182810d002201ac06c82790af608348d5804f085634a2182c02f1389017e372805f1e860aea169c2cd058d0b3e2a485530c7e3ffa155d555004e53ca104ce01069900f61048293007908265008a1904b226b201eca010412090450082bd1432569caa387870fce241c0f5821113da57240678945256a285c2098a1b2c6603b49b0803c8413082410a89f51432569caa3877f0ee2291c70491b9142a0aac50e85bb0cee12d4a498eb50516276a155ca192b4e551c3c387e70df647bc50b8f190a550a4e10a8e488413241c16481eb13d906962dd904a828f013c00c939905220002027c04f0412051c2679296828f0a4c104804f2532051c1498209009e4a6400c889715da182407d836b290e495a0a3c68d073a16ec44b85cd0c120dac82794491e15013e34682ab073a0694027801911260b5419381472719069637780a90032298c94987eb0f12495c0d242ab8d1a02a400c8aeb05aa495c3c18733009e227492981eb15a5082600c84a104120aac02a8fa10d322baa155c29304120064250889d294a0b5444942938d1a013a104c019094203dc199868d0e060d34716810d041250f407b833311260b54a0a86f10f0e1d04a26889b0b3e562444c42099ae64864346834d003212841ce80b100aa2da4917808f1989049607b84a081b301ac00c85ad00d602a41498aef04f20b9c13381170af6082415e8019059e036437e825d23ce0aac57b40d9824a0b3c03580a905262bbc13c82e704ce045c2bd88cd04120af400c8aed0df2479c69480d9041a1f0c44b82d315ce19041c7801924c6135457442d38ede43d2092c2cf00d602a41498aef04f20b9c13381170af6233410482bd00320c3c1698aed0df2479c69480d9041a0cc457087c30442225c0928ae72b6e43d41428334824b02a4b2c82e7024a17446cd837303de3f4474642d380d602a41498aef04f20b9c13381170af6082415e80190dfa097419391e715ee036410642cf80d615ec00c8893059e0c9419384a100220832167c06b0032224c10482bd27190aae06c91970419099e00c8267111d0a4e3288291a7ae02a213cc019276e24fa134c06b0413006455f40d98032004425082bd00d6036435180ab0af60e5c2d68dd31e1e44c47af40efa09e37841fe8ff681b301ac054857b03d607bc0f6801103b20bac06c9363139a19041348d1919063222035c04f015207bc05c806b015a50dc06cd6bf2a39033637f812b054e5b0c741404f809e02a40f582eb015207ac0278019019a4b8400040cd809e02a40f58337003203340378cc7126a384489d88ff1f1d033602780191286033404480ef128218e449f80a903da07ac89d893301b22de475c893908264a443b687670fce203c32f8935237624f40e883a281b324cc4a184a10f2a1deca0a87830f0e1dfc3b587410ee24a4415591e11272069c498816f251e13d4271893d126e167449d40cd815207ac00c80cb266a033c89d893303ae128420993911279013e0279213003224f449f841b0199013e02780a903de02e40358fd1015901ae05c89c4809f01ac027409da14a436431780ca809f016c0778117015207ac19b804f01b202749f280190e22128407c85191cea442c91d8e7322b6176c647409d81524cd404e820923a202b4167420983a607b499a93fb24de3ae402d8337085a082206cc01900de331c7138e1f01f62aea027c0b900b60dac13c80190e220e7407780a903da013c0e9838b266a04ac20891e3013a3fc438b80d90e35013e00c839d060a02c425080f9009e006470f82c9297509e60eb839d04f22d348f180ca84f309e466393e484f3016c1b580a901de07ac19b8019284e3c2c5768c8f1612072439a8f5c81df02e400c80a903d607bc1488ad7042600640548acb15aa24bc0568fd1156a17fc332866304aa03bc03582792d8619cc6f48ad90bb61a6a148c019015207ac56a86f3125e0cdc565932103920a440268069198e0b4ca0185db018a032485a8da315a20fac7b79139010e502c4ff4291815207ac00c892f159607249908ad506320a4caa287831026))) (q (ReplayFast.packedGroup 6 0x6fe1198f4682db0b040004165872e390a07ec977141603dc5a040b7816e0a4407e415f89be41f207ecac5016e2c5c57682d7000102de05480b7127e0b9c5768ac505aa000205bc165162202dc87480fd15da057c49f8ac506461104283953282bf0bac0df40fd95da0c3c0b28b11016e43a42508701037e0af40e18ac506861a04373815f099e141c27e8aff161a03f40b687390e761f4c3c083572a8a1b4458b84dd0c822c220afc165162202dc0df82eb0e021b9c12a863f0c7a584c329807d06c502de5628aed016e2c640df816516220bac49f8251113e4a5cac684a0816f2bb458c8165162202dc27f8b0d0cea142457f893f099e2b14304815e816f2c6405b889f158a094649f81bf02ca2c440a382eb2bd22bda05bc4a115aa06fc49f8117099e2c6415e8aed0de250543c18733158a242c05b8cc8837f2bb456a893f059200020b2c93f158a2bb416a8165037e13b425041bf802213ac58c4165958a43749cd90dd00220c8a0aec2c705a64f52024c15d0091058605583da82bb058414b82988243070404781208043315c70c8020827704ec008815d02ca13c441a416581d205740b284eb037e094454141bf827606d60da9299039506d694c900e82cb476c0aec13b07aa02a209dc155073e06d40ae813b09be13dc4d989b711fa26ac57c85bb0392032c5e789a48277133c0aa839f036a057409d89bb156224ac54484e10df606fc55384d115f2032c31b835b0bce4fd40b290ae836b05545da89af09ee2a620aec36102aa13dc8ed4155899e055421084f302ba0e945498a83036a0946442825d155106d60548337080206d421688d721e208641208fbc836b0b940658aa915061bec49281bf151a163c10a8a732b6a05041ab94e127e90576128842109e621fc267842109c210c4441815d160e026c491891d036a032c1c58637298224620aec4210862133c2708883160e057422181b58c3e100440384a92c2a06d4224863f19fe546c03e415d80ee19fc43d8a7b00aa1144200815d0a51114653d887b00aa01dc2e48d4c8887032c17181ca88631c0427084f3086246244414431888610c441444438cfe21fc251900f039510860aa89b50e02133c8c78361936e26ac12e886082bb0574b0a863f199a59dc22841cb85e200020aac4cf09da46b4551867f11fa072c1b08b5101961bd44db841b28a21f8c3d3881309d213e40aa8a250a0a1084a1d83f91362269c1d984432b09055606588fd02aa26c4875964b000113a64db84d584ba26aa1b0c5b111fa072c4db841b09aa13a41b085050c3e585432185028a0b26dc0658a250db613e617189aa89d326b42748f2d136113a605889b7015217142e194291356032c171815489ab26dc20d84d5135a13966e680a889ab218447e8521073a015421980771a811346553809b154112f6b3580168303403c0004175806655ca03fd579097900ce03f803302ea06048308d9a8067060401996da899b4bcc17544bd96820c5c59844b59d3e36ba258d3b5000112ae0f6801686470c9419184a08953141c24684910366346a251c50706de2d4223dc2cd1bcd09e6035827882fb0c6c0be44759d82173201fc03f0be5100630f840088e7408405540419d360102237c01f0f09117607f9308841700ac105440b83923f621ffc5750cc10fa61a991fe87b300547734035806a3182001c4db00050ea63d286e6817f02fc1d643a388264d3a00ed689056e007214cc281053237aa0b0ce711e6a09fc02440939c0e233a048c0911142024c43840cb87d22aac5438aaf0df602a446883d903ae26e41d4805d019602240b0833d14ee22d480783a3028205a20b0ca8711a20fa455581d7015201740658dbf07b226e445a900f05e20e8c89e816087f710ac92c43f188562c1a1f4d00f150e2abc1f489b929ba22d21f4c3d901510f96275953a87b323441eac05d2a410ea65598a8713721bc41d4888912520174ae4808909ee242c45a43a9955e26e45438ab3155624a4196841b2872362a1c5c38b124d0e8e494934713710e2e494858f123d0e0690c804f1c690dd6493888700aa2a3a153c2a70ccd0d9e212952286bb01bcae94335868a00441a14319a872268416b8956824316ec41540c380ba0314206802d010214bc0378063018a030c00b85b72416048438e430588f63afa158c295123504de14c82971bf9037e2e6804f0022042405481eb2a72421400a80df130103be48982d5141901c652389c880a721e4536825d14e9013e027803700a602f402980ef009e00cc124807102ee060c097407180e2013c019875680e303bc03880110dfe043498a963080e303bc0f58070825f0ac40dd407185e2014e017803300e2033c029835d006e0eb426c407180a601c40978137021a03bc027803312aa1d5a097c35d025d01c61ae8071025f403c182407181de123c02983370865014e0278389009e00cc01b80ef00e2014c18c82490e4206443ab86c10d761abc2bb812e80e300bc01b8c2c80a701c401b835d066a403c02943358066013c00782490e1619b2038c02f1e3a104c027803306ba03bc1b38643200e4c74a8f821504320dd4038833486eb48dc342951505aa29b443d83752a3a1ecc41a852301d10d9e1ae900f005e3c74209804f00660924187839d06ba0d9c6a78431246d0d9e1b38335821a004419a4367805e) (q (ReplayFast.packedGroup 6 0x30c21ecc01707b20f56841801a8557031419b80b9025a087c31485090ead087e663806f043e129c1178000843f0f5406280b9066e05246608337018a05241b5805d00d2032410f96db0556159c114865103f6233c0f2874d213246f47e98f0b0b2d0f5602d821f8c3218841ea8b7b043e1eca1edc3470b023b0a10fc05d00c601a403780b90822087c25e92ee87ab07bc02e412d80ba04b430e861707a904b609686230c3601741ead2a7017104b65b883d50ae21ac40cf812c87ab031405c805d00d201bc8ef8a470d82315a1d2ce191ad90e7e973966d04e10e2e50c886904ba28021b0c8151d450d2614a827d1c250cbe05e821285bb5704b5c892105aa29f20aec66d2afe057445a42c98066150a140ce8b05023b8a077c0ef13b2240416489d481df03bc48282bf120503be16a82c313d5025e756809705ba03ba0f4c1e91a950b4e08681be858b542407c80fb13c10aa62b492fc84c7013c85641c388d2387a014c0291be1069e008851082d70cf48fc416980b62f240b482a9011505a61288bc9065e070c0b4868d034e05ac314810d078639c20b4c1c3182a1bdc4c5805b11c6069c5118c1716aa0f0c1928441067a2eac0a081688387069c0e18c1705a6262c0d38a2305ce2d5408683c317120c940be8e2d067a2eaa0e1c98b034e288c02d88e32b1a2d520d3c98b16aa016c5e481c317ce238c02a8011182e1bc40e6832724ae0b543c187870efe1e0439987e70ee21ffc3ea92931812303c1a48c15058a501c5c48ecb034e4bcc1318215252a2eaa1a4c1d51792004460b83270e061904b03959f099e303483e86e70bfe57ea0e1c98b0386303c874834902d62f2460b8b5524ae1e043ff832702be303421591508693070c607842b235509b602d889683872f245aa826d00b6238c20e8011182e2f2402d88e30826070c8d58c152c22302440c8b548387016c0e188e284db465c136432f93160b545aa42d3821a0f0c70f42a984ae238a136c011182d070e20c8be682d3023c0b4417d82820b540e18325022e099415483570da21b4c3ba817c834707ac0f7812b1e5e0baa05ec26d066e02f46e680d8817b0cbc05e94490346433c19741a3865e02f4169833704da068c23f845f14a6279c861857103f61eac3918e5b2056374c8148ecf08ba3cac0b185631e4642ea05ec26d017a0362197c26d1f360362169c337086609b6136854b08ea0e7c583839f04da15c42a5847506c20be41a490e9071615cc169810d112e2d5c5de832f0af655bc764439f84da0d2403e436184da152c23a86c3069215cc03e8360871709b42b88ac1034509b63ae8389017a46c47298f9a834702a4364833709ca02a405e834923620df4005875b1f3638cc13681a329061c12096c12d0e190dd6189868106610d8629887011b6901ee346807a86b70cccaa042e38dfe2e92151c10d2d36387a0dac0a9152229ec546821514de362a08ecd8f00123c9a045c1b514c2592454281b5124e022c54a82a314d2045c53082c30f862aa41718887038e03ec92580cb2b1a0ba44db8e1f252e133c0c8811c854706d40458a9514c2182449380fb05c6221c0e38361150a1bc492b82d50f061d94151826306b6032c17894f721aa2a7a1adc2e3110e249c0da8a61150a56344db835b0e06249c0da8a61150a495c3c087ff06c2022c54a8609252e567c4c64361836a5924530435b836a022c54a8a61124e2aa427387eb0f12495c54242318c1219dc18e9226823b06d4493808b152a0b8c44381c710061e1c3f384e715521e043ff87830f9e3d2427f8aa520fa17fc4c4811d153d06d60548ab1036a0cf45588011136e29d4045810d124e2a5407c8a8514c20b5470f82f129de2aa40da830f05c6221c05a8fcb02321ee454f41b5950a2ac400889b7124e022c53083250881022e54282e3036a405c554808b15620d84493408b815206d45548a850dfa0b8c443808b061e0d0419e8375136d022e045953306b5022e1ad861f036a2aa42868501136e2a940a189b705c6221c54286fd00323f6c526830f2b8e1a041188f9b01150d6e1ad892686eb29d41b1c1411fb50d6e06581b515520b8c4439017027652043f1873322da0d6c547807706ea10ccacb8d430a1a2a721adc1b505c6405c0658aa914c24f8c534835b2ae22a7a1add16d05c606d455490171f8e56dc0088a9c836b04ec1ad81b5136d0d6e1c582e306c60dd41f8835a87171424283838a86c701741b1438b86b626da1b1c363136e4a64b3782f11a210d8e171888702b6023c6679573153a338a1adcab114c20b8c4438a852b1a249a171ca8507aa2a541ad921705c626dc4938aa90dfa0e921adc2e3136e249c55886f106b62aa4277838a85c70b8c1b180ca85c70e7c49382e314c20c9c92b87830f02204c3ff813b29450f5649383d515520d8c06583db21d22ac489b8a6087b7249c1b180cb0dee26dc1d2c13b071752dc530436386b62aa41c58363074a2a521b1c36301510f561c583a5924e2984a77948f136e0e7e0088ab0871750044934363950a29841c5870306c50e2e5308a85124e2aa437e82d500ba29aca9089b686c7249c94c921715f2463c4db8ab1154a133cb6a4361a32e29821adc05d27c90d0e7f083fd1ba10b9602789e485af107cab542d3866e1a8a163cdc71c5d0a662ed8251803202da119c5691dd5) (ReplayFast.packedGroup 6 0x12540ab84c51f2901a603580a1018e098c716809f0132005c075908f045604fc05682bd085e243c044805b066e001c209816f01fa01a491d838d0fc21cec9aa8a0f0b7654047e4406980d225d20b7c06b0142031c1318e2d085e243c044841328a62cccaa387870e8205bc12c89b48247304c091418d843201aa091c2c528a64daa02dc05b031a185c30e812300d603b47d1418d856a048a0acc08b03e25522091c41d070e49f408dc64302d9016e02d906b00b6025615e866c80b70cdc003842f002e104c02d811b0022043404a830f085203ac47a86430dfe0ae4b09867f1db2514c9b58e751c7a18541fe83a4812b004408d8337085e005ca3386ff0129046e03583371ff601ac19b80170236108404a411b872a10b402d84130236048c5008b91178239247f784ed02b1048e08d839500b60cdc0c6836d02460a34827418d802e194404a412382360e54217890f00b60cdc003801708260db4146829f0766149407e80f70fbe1f4c1a883cb031a048c2c980ad13550a7e217890f066e104c4bc8977120a259420086f917aa0c6c0a089730fc219e439d84b907d64d52146c42f121e0cdc209828d12f225dc482896508021be45ea831b028225cc3ef8e890cf2461a146c42f121e0cdc20985250fbe1dc41d9829f01ee0a3450689f321ae100450343b3882610bc48785250fc21ceca3e81190766127c5068f7d14090ece5cd8f7d17290db626984ed080228321a8ca0d13e610048da8a06831b0f2c01d411b872a10bc487845f085a016c3468337000e104c59b8949107220dc4ec8b29168213b41a886f917aa1f8c3ef87e70f4e1f4c21888b508022cf408d94af0cf20f341b684410886161c2e9818d0bc60f8c2bf83b28883016c1ca89d909da10bc4878b4117aa1f7c3e9833708261a3422f842d166e252441c8837086222d4200811b0796001c00b8123088202b41f18a5700b234c2221c59b0bca426a220c337209d0db61b685b91fe910c63f188130cba163c220883a872b10c403583950035110636d86330c6a15942d94395866e01ac00b80ad11ea10841ca443180b6001c2099453099e125c5d0804f021110a69c6810a872b24440f841598df2407a091cf931ec20f8c7b9405b8022016c1ca8429066e01ac00b88f5084210040758007186201ac0038017018e46040ac811f8246047a214c01b00d50e561ca80f100b6001c8394395872a0002210c33d1f4d0e5619b805b002e23d420080ad002201ac10a842f13f210c42108975172e28245e9814109c20e5491c4421884228dc5d98b5b185245a41cac7390ee246e202dc01100d60cdc003842f002e0e5408682c5015a23d437f9467067a016c129842908632cfc2108b66885310bc00882c5021a016c0358337002e0e5447a86ff28ce0cf418780ad08520bdc5414429885e10844cc8a37176613cc411849f02821b44924873888431bec12c89b502aa1a1a1cac10d1c3e0b16162842885db0b54a6e424f88b20cc20f4c337000e30c20dac6372691001e2168007017a07a40da92a9210e279ca24861f002e4cd40d5824e836b001c0f495fb002e02b41ca82e9017a0af421784130862022c05493c92a4206d421085190a2a21d419c8b4329920bb415095431e0110c600b8b6a884304ec4b141e983d24ab400341e985d6001e00b82130162000478e841d0cda04ec84389e72892352c76e90451cd6117c2b181e9052a001a20ec017042606021ecc58f0b26032a1ead0870f710e1e00b821286fb261400042d788ee0002032c0650d9a121c22a810c80cb425419b80bd0cda019210fc55d214e1ae20bac21b1fc605240ba821f017a4f9c0454175843e02f400c817504924f9c05b4175abfe05d492c821f198e279c056831e82eb087c05e8cc713ce02b406c81750491087e4f3866d13ce3c4a10dcfe30292007c4f3821b000240bcaff845f090e120481490250bca55fc10f90c3205a182c4058755205e40b42b28ecf052e00640f1421fa05e40942f280011ba6006476782972585086e4f3902f017a40b42b28cc71a823b3c81593e708de0a643a7875f048234e4130401f9fc605241ce821f017a331c7678d41212a40bc00f902d2056157400c93e708de1d3484c85990a761504328821b0d7240a43468605292a121c828421f9fc64254000902f2afe19b410f42aba12a19b210fd5751d9d06ae3ab834c8347548c342414998823512096c04f2d39032643d8dbb14f5031605080c2817301ac2bd409d85ae4e7a034ca0901ee2cfa031c96d1296539c4834017817204b400b8cc70cd9005e02e806300d20324037821f06fa152c0628717010e16dc0428017013a052425d967903550316062821f00de017403481a3066e018c06482170eae0df42a490ff25de104210fc33700ba018c06280c9043e107404e421f866e0314618812d00ba018c03480c9010e41cc10f805a829301740348063002e032493784c9098e1b840a441a38192004402e80b91cd204b40318069042e005c93782ab0192017403480630172085c00b926f043200440628e6900de04b45a68491148e111435d81eb054e068c12242ab89260e1a10fc017013a49bc5de4149825a017437281eb198e19a41ea412d998e04b410f83370292017406291c7093904b6096821f066e052402e806300d2031406480b9198e0aac1ec841d810e))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c19b80bd018a030c1b78d1702b9005e00b80008167033405e80c3016656cc1099236816717340668389017a031406190f7046a084c43b80b314c20d9c48c40cd96ee001c20640c5818a0e240b240c5ad9646c423f804b2186030c35f80c52b660cbc91b40c588be2c1c6bc8722818702f4062804901861d8c0b840c5817a06cc1c480c507762712062c1b3071204041cb840881873d1470f829b050a39fa059c04914b102861ae8fe72ba5027e17083c1007902663318665090a15d41868c26810b15b411940639da63972026c38d0fc21cec3f1873300aa040c0758135016606b2025c06b00b6001c025965721e207ac10a9135007a54ac20b8415171e266451b8bb302fa0e9a025c06b00b6001c89a803d0132027c20b8415081a103c38e82150096086412085d1010a5934887952b146e2ecc18a83a2807b0354003803d03f60174a8b80a921e2027c04c840d081e1c74b29821921fa3ac4326844f095900f606a804d00d60cdc12480d5009a01ac10a805b000e44d403182bd007a331c069910f037a126ca95855703d60a4c07380a10f16045c7ea8ba280c70354035809f042e086402d800700c6155c206871d03da02142e8964d0425018e06a806b000e44d4061910e809b0354003806b009a331c12080ce809b03540358215061e04440268b4b14b22cdc595883303d605041178b1d2a8e252c08b82fa809b0354187806b022208540039135009a259c4c1896d123e1bec0f5822f12b6018c13282f4809b03540358007009a443c0629656809b03540358007226a08541a3830f0222361c207871d066e09041cc80cf009a033406a806b00b6261483d8bfd1c8a2f02088c007226a280450c89ad120e276cad386fb03d60b541ab89ed0f061dac088821513e9044648382650549035608d816f16e603540888d290b7e047c0b780d50b7e0b2c0c7411f978a28ac10a8b9081ab046c0b78b73031a2e4408f82bd0b7e03541328149054a2f145d387690ee6524a08fc11b031a2e440b78b73118e035408b811f071616fc11780b4823f046c0088bc5023e2efc94c88d502de06345c884f10e0603545b985bf174e08bcb17826501f63eb477c81911c3d047e08d818d172200445e28677118e03540e3811f084e4adc1f2411f9782046e6948215023e16fc0b780d5117623040e4811b0352055a08fc5bf09b2073412e818d023e07ac5c182bf0352048c60141a984ca0afc188844d2571063e0a4800082470044091418d842a34a20b7c1eb09b1055e46f801110d105260088d29042a0af4091c38b01aa046c08f80b5022e451c5b9411f972209745d1411b9176231c0be88c081fb0bac00040eba06e06a49aa40b581ee0c6c05a40d592da260c12e8850816308e434a82a880cb091c75e405b800e019402680cf000e3b3c03281ff0482001c02d8fb28143001c19b8fcc80b702c402d8065009a03540508293000e01341d640d5a5522512058c0a100d308540f84065800e019402d8fe300d202c4ae98b4d01aa11e467640d5800e3f8c02d92e30aea2d340ba8491000e3b3c0038fe300b6574c97185750ab62d3422f81750046052411481e51cb61d443f98007205a4094817843f054256e47ce84b30d1a056caa585148163006c034c007018a3502032c065018a001c207800706d201a419b903280d30cdc02d812b0932001c89a954b188201740348a4706d202c41148ea10e42301404385b72cb61d3c31784b30ebe0354075845f0a32098436085db2b5903ae602874b0f760da421d8343204d01a6003944080cb001c6a0405b80b601bca22405b80b603ac03280690aea001c03795072a2e026404f83c71d625074953406981d60194034800700de1f24a918e6112a50196003836900b6028484a821b00ca3c847d940eb800e05240458069800e0cdc81680070bb640aa02dc06f0037001c0674017857a19b48074007800e1b9400b801b031e251200dc007002e03ac034801b0236016c0758017000e01a400d90f70672022c21785ff121e18c4209900f01963f1c8499349102e26ac47d8a8281d701ac00b952080d3001c00b806900d6085402d8581068e0cdc00b88f5201e048a034c64301d619b200dc6e50cc6063c178400780d6005ca908007002e01a4265842d01fa006c267805b177601ac2178413042a05640ab811f03d608ba0acc3470b0238b2034c06903d1055e5dd8be31a425224a29401b885a03f4027810d091235cc90c801b012a000408680fd0912055c217805b000e005c20980ad0996394402d8bbb00d6005c10a83471af9055e07e804f08fa10bc19b806900b6001c0ab401b80d6005c47a801b0226420a0abc5151cf6232c6f141239a12056207ec069066e001c62b406980d6090403440c7892e0294074406981fa10bc003805b00d6028406382631c5a005c2098069057a549c216811f97c62e64a298d2080d301ac05080c704c638b40348337000e005c7a3811f1f2a101c2168b35130a52249b08128823f06347a38007066e3d8c03580c7000e005c203842d09822cd408f822e80d301ac05080c704c601a407e8017037e17f403580a100b610bc209895112ae0c2c48082f3042a251a07ec06b0142016c743406980d6028402d8e8700d6027c04c801701d6423c11582bd0142031c131805b066e001c21784131c5a048c03484cf146a) (q (ReplayFast.packedGroup 6 0x560619089002a43dc0b6866d091611fc061805d091e42fc09583b907c6068a00ac16d08be0174054801907820ecc00082d90582190c0f980152b5e0a546708e3b1cda0ebc29b416d81860f041d980e901f605b470f804f13ca043c06e9007211105b607483b30782449c16c82c105aa077c227816d091e2a0a0b6c0a90462085402940c3a24e017433680a9019e15d4061838921ee022c0b6864303e6077c1d9801527e207e4b238f3283f312141b9969708a5030e336805d019e15d489380a901861864ae5816c818743dc04589e70aea0dfc167800b03f2077c1d9964701863cca1acc15d0115011e6be804685eb09c413980130e4d0b461db822a82bb135417a4047842a014c10c821701160ecc7e08047071200f41ec95270ae646c426187fd1f61011e0458fc10bc2176c2ef8d1d076609240ae8eb5011211bc3a98793008e0da418f80110276113c33b869e808f3ad468e8fc11f3e0d6409d845f1f9210a40238e2d04be0ac414482d11e9a4c0478643cb88220f2c2dd84028697375c70f431b80fe10e4a87411381c20b2200ac04f255e00540894207840e354c8f8821e8417082c0bd90e90a0e0e1c05584fd0e023c0c801941326ea19f487e817b02a6478c1c3905d177a0c6c39b894d06c20154611431b82ae28445a3831b173d082e874815301da4bac35986a721d20e347838480830f02ac0bd80bd08a900a61a5820b005103b60768011042a02aa093d36b222e38b2076c127030e00441c38517099a03b4174420f85063812067d069019d049e00883870a2e049c26692d1041e077a0c3c011015505ee24383a702f6061c09782ea890f121c381824101b1121e12083a7032644bc06c404180820e2a20bc419082e08b2240d069007903169389034800f001c0624235800e08d204ec0070139032600380c888fb001c6c941a3800e068a23ac0071c5111ce0038d7a8547001c15142c7800e0b1a0b0c00702c1099e003826680a7001c0294091800e0242106c00704190c7e003831e88d3001ca3f4461800e118222ec00708e50d7e003835e82e7001c0b94203800e080a0fbc00703ed11660038f0e88ab001c6f24371800e0dc2228c0071b55011e0038046889f001c41a444d800e55ea225c00719b1112600388cc888b001c4c74443800e144a220c0070b5910fe0038f3a887b001c6e3443b800e14ba219c0070f5510c60038d16885f001c348442d800e206a214c0071b41109e00395728843001c7d4441d800e3d7a20ac00719f11026003887287c7001c80b43db800e22921e6c0072d350f1e00390d2878b001c46843c1800e1a121d9c007246d0ea60038742874f001c2fb43a5800e1c921d1c00715dd0e5600395808723001cab5438d800e4bd21c5c0072ad10e1e0039336814f001c05340ab800e02aa0ecc00703b10db6003885286cf001c42d4361800e22b21aec007114d0d4600388b68693001c4544343800e22aa19bc00711610c2e0038848860f001c44042fb800e21da17ac00710c10bce003887a8597001c45142c5800e223215cc00711390aa60038846854b001c461429f800e22fa149c00711890a36003884c850b001c42f4265800e21aa130c00711cd091e00388e48473001c4644233800e2382116c007116508ae00388848437001c44d41e9800e21920f2c00710b10786003884a83af001c42e41d3800e222a0e1c007117106fe003886e837b001c42141b5800e23da0d4c0071179034e00388f8815b001c4274079800e234a02dc00711e5012e00388ae8037215c003c00703a6034a003c1bd00b607ac00382eb0351001e0d4804b00b602b400d80070c4206d485b844b072206a400387b30cc6199403c41bd8352012c02d80ad00364b7c0da418f86620dd4365405b815206fc0de818f00b6012c10a8bdb1af906fe0548241003506f609d805b0116106c0c7801b011602245418925136a1beca4c41b58096001c0d6c3c9075a00f203cc079081906a6000818f00b606a4a8a841b0116012c78e41a98096084a0c7c1d701a7012c00380d2831b35ac1fb8e6e82fb08b41a4836082e31be415e825b04ba26ac2128171141a163c9d6863903d627aa0b8c2e713d6298c482415380964bda03bc171009600040a991c700ed04460888dc482e3012c108807682df4be4406415382a64a6430f862102de00c4381803d198e509c337812b29ae088c1ed415382de002c02587031b8e43240b8960702a6331ca13894e82a712fc1d4815282e305bc018802d005e002c02581d50a5a1c0c01e8171080e290c40680bd0cdd05c6230945e82df012c4e3416787ae20320b2c04b245d01d6016807482c7180c0da415d8ac6157475a4157821a04a4716414b8a0e38020a4c007086504c627a94848247052c9f4406f92ba25bc5ba82c3167101ae2de87e480b7016c035401b8036012e037804a823f1e3c78b411ba01e3e041604111a8be058c51d40eb905a4ca40e140e78aea1172058c54f01621d442a2843c81ab023c04b40cf878a00f2062c413018a03343d58413018a03341c48166819b0dbc58391b0818b2ddcab340b3866e033c05980cd21861a3405e80c50186574c8d8905b08be5b2445a8e3101aa08a40008f1d137a07843a887f301ce195c79a8d51026220f2073d04d0c263cc206ac0bd28fe35944a983071295033e00880b2819b) (ReplayFast.packedGroup 6 0x8437f809513b2282c37c817114c619ac32189ea812b00542118055004202cc04a800105ce2d04a178b1a8167108c02a8011072a03dc05981390e661f8c2768524816714840038061061e008415e8197099e14943f187e10e661cec0818134815f00840cb40618042018405e932280c3008400b82e28043005430e80af1d32018437f86cb004200547e582128043187c95f86ff0166095433f8663002e018401040b3802a185c30e861f1ffe535c00880b3005a1052059c61d0c3e03ac8b180b281d7187c0368061002e185c30e82cf23a22dec40640b38c3a185c30f8fff0c864eac893806101660044093810d087a03ac117811101dd0186360861f0d4e1bfc30e82550dce535c085801100c20b4c10c82788217187435386ff0dce535c0a7810b00c2187c00880150d8201cc35e806d0856144420a83d31ab1053e03086a70d82187c00886ff210e1b9c32081570283050476180452a4d049e37f960925665b0a085c0610d7a1b04059861f002204347168fcd0eed018630f86a70dfe1b9c32086c1029e1874a6b96310b5e25c4a0781270216018412a86bd016600440aa80ef16420574194818482bb2cf49b58e6282ab02ac29c80f2829f042c35e861f0022543c23094c88217187c1d040618c3a1a9c37f82552c620044085832306220c94093806113d1042e35386ff0dce18fc12a96310d82185c30e861f002205540a7810d02164dac13d8e0c82ab187435386ff0dce535c0088223062505061ce8f071d8502ce30f80b30dfe0954b18814112ba00020a0c0b30dfe0954b18861f002201bc08541278dce0874a6b40b38c3e118c34086a90c3e00440938141021a02ca093c10d024d0506188832513ed04be1c9833680f7117c03d405f8dc2017a08fc0bd04910466019842681a300541e240cd81a24402050c0072b6603340504101817a5b02074c19d165d037e844845281b7106c1f24035806a0ea2001c6eb0005035e0f580a8819307140e082b8818f02f486a89fd0b0a08fa059c4611c59027e9cf8425072101f61c882a280ef01dc1094043800211ec14040179d32005c05e8023013e010c83182c70091010e011809f1d3201f440880bd0cda005c45a8e310166006405c83b303ee07ac12181fb023e078c021831b0e961d4c3a8858f0ec21cac3f9908302ca3d747c88efb01ae387a059c0230079027e011807d1d3202f4336801704263c74065808b1c6200f41d9836507b20b3452f407d802e06cc0594017800e005c03e8275017a17d483b929b017a091203ec017017a001c1b7807d05ea0854225407d800e0dbc21e832e80a75a4c1028df880470dbc0034017817a001c24782b7094e008c05e8213002d008e2f892410ab229742a8951a803f53fc7c140078046004402980ab000e007c04f835f00321104063807d0b96169c6c140c7815602f40008dd302c20244753948a800f008c008801f013e014c0038101072e11741af96aa803f007c02980bd0cda187c2e6402380a6173200fc05304da014c00c809f017a008c0638369000e0e5c8e4801f2a4634e415440c7817a031c33680db0192013c05240db86be027a011c0530152027c05e80c70cda01b4011835f01932d4c0524023817a00041ce8369000e0e5c8e483bb1d9e007c815948b200a008c1029430818f014c063809f01b6014c2e6805300320044250826926da09e2063c7cd01bd027e02985cd00a6004404f8433029202ac00c803d1ba602dca2d8090813f02f402981490caa1904095809f0ae65b2448a40c3809e043a029c053002a02f41098389029202f40298389046a1144788866d0ae210cc43e4053817a091406181eb071202f402e8053075a0da400381750345030e1c4803c817f0f6c23e82d50586070a05ac149081d018615f800080a70e240a44047808e00540c0404785e20056030801521120174067401580c2011c00a80c9016a031c008844f0406014c061818b02fe04ba05ac0bd0152013c019824905d202d40c88183245a5862023c2030192004422780a900a6011c02e801500c203240bd80cf01d200f405f8011017a101c0a4880d253213fc16f40e9802a0184067817b017a33041e44053876601fc18e832700a6096c14f40c980c2005405480c901d2046405e87568233198c05e8255061a085c10c867f02cd03a60308015017a02a407486ff0432372a074c0c9002a02f43ab80a8819305cc00a817b0152011e02e804681872d5c07484930766080c40e40c1809e541205ac3c10766004422780bd015203a46b0804f0066043c927824880c3077c0f9801501860ecc1e086430116018494c80e901f602f4b4f9095299101860308015017a02a43ab817b063d0186045801507660f041b482bd0152004410a817306e20574029814102aa48e439f873b0f621e04aa382f3084202d420f811502320304202816d0192176c03083b9205507ce0fa81df03e62a6c045801501860b4437c83b307820af4911816d2b6e03c41568c8883eb077c0f980150186022c16883b30782190c15e857503ea488c888816d089e04643e18fd101d107ce00a80c303be022c1688b65015207e40f980111f9608c60b9804683e7022c0f983b283f3022c00a80c307662d94321936303e7113c05e82bd27ce50d420983b9233a03220efc01501862d945b5416d94fe097418340c385d2))) (q (ReplayFast.packedGroup 6 0x1bcc3f1838f1026183c32d82bd056e3c1206ac6bd0d820922043c6b30d4e4514b1380870c462dea043c6b30d4e451418686c10d7a00845b880870182052406a80cd01f20adc38d845522a903e636086b30d4e451401080d5019a1af418180f90e361154124838d01da45d207cc4070d4e00843598645060503560d380c189fa16da043c57523a6067c006822680b7016c0df822d054a490c0d4406b823201ac0868489091602f4390848b010e122405e84071019021e663848b019d01ae06080d900d6021c9b08014810f02f40198249030605dc03581050912122c178880d010e46fca1b40c180d6041c082929905d60bc477880d680d7004431486632626005402782e7259239dc75b8033017a01ac12480110c5203644ac82de80d70044314866305ca19947ee8033017a42544ef92f9186100fe00c824900d61284199803f01b208341ba9002807f36a4027803e80d7092400880a900d63bfc01f8ae101c2013c11084aa80d7092400880d903aa093c0ca819b009e1424b6d40438492007600c80b70086007400b8279041a16ec99e83a325320304055834d094236cc035841c80870364021404981f200f2021c66d0152471c000401d824e0074008804f1abe0364021401d824e035400c80a9088203640248e61029205e424b95a10d760072093c0110e02141c00b8e008247128405b8441233e116206ac0170d9a133c59180610022006413c83a304d21284220942b01a904868b282ad05e904460bd8094821709741a84103973a0a4c12e8bb681f3083413c8147017103de10281371ddd03d61a0806081830c3c06040ef862e0d72075cd6b17ee39ba044c0210111035620e94588183018419840a781aa0e42040c081014d02ce1a68123068902966ef8dc907ce376a001c6eb0c6e0cfc00188252c4a1f2c2ea86588113008c68d404d821a16ec737403b96820d2420f80c1009a0224215960b235600ec27d936b1f19022605289d908862cfc0268b41017208540088b29168a19dc05980890b76036c5ec830f0bfe047c33640b380222d141d981eb1636110c59f8b412aca13ac3f187e10f9e1ebc1e58383071e472c59d40a59682029405980b8814b2d041a48b4500322ae409080ee809b2cdc00c8ab9014a1c0c1a4804d168a2d04075821516520484acf89d8818341ac45a80f5018210acb088b3b076607ac2078b1b07064a443b687d125422522060cb3f116a2d041a4894904b64a240608a5681eb2d0445a8b370692252462d8b1b01e707ac1d9403b8692276404780eb1682107c59e803b07e210acb088b39021a4dac6e98b3b070e10dc22b8e5880772d0407980eb06922cdc02688b50b1e16dc01d40f3802e2d041a4841f01d603cc07a83f1085604349b58e5e81eb03ac1a48b41166e013445a81eb1636316c4a440f3a4f60d22077c215165103ae59e8b4509be2d042dd86ed0172085459480eb061e1fe2075cb41168a0d2405c83b3042a2ca409089d90b6e10340f68217002e2cf407580ef01461f4c90387df22262cfc21581d501ea06ea077cb3d0cea02e41d982151652051426f84b7086a2d041a4812113b216dc20681ed042e114c07580250d9e03bc07b8fb7088603ca07bcb3d0cea02e410a8b29028a137c25b8435168216ec6298b3881e72d042dd8349083e3edc59f94cf17b103be05183b905663d6ca1b40eb849202e2060c1eb163502ce59f86f906920184187833d06c62ca2052cb41000e0e740a493e680d70b540ad80a500d603ca052c70305aa056c191845f002e02941a680c10362581c6b981b70166120c24580ef25a203ac372866302821a3a059c15b002e02941a68703018202cc33586431a3d03be24184c681d7056c6b994ed02dd030626784fb0182050c88482cb04ba02da060cb0f2b1a086a059c15b017a01ac052834d03621c0c0ad8d73069a030406b8d3b016e083426387c704ba138c10d40a58e0600840a5406b82b60c8c13680b7094203e4279845f057a02cc052806a8167128407c84f306e20af4059841d290a1cf439990f315ce0a44010863a8167128407c84f3057a029637d941080d702ac05e841d00d650946d9404d873a008437f804d014a2d341bd80050c76002c00785ab054e2fe2026c04d014b018404a817b014a02f41ce814904dd0136026841900c202540bd80a5017a0e7401086ff26c657ec8a9823b08f205241f440a5812a02f402680210dfe029428391530ccd02961ce801100c2008408680a5169a0dec0bd93630016003c52182af1b4e32247a540a5802204340308021014a05ec20c8dd32766023c48440a5873a004408680bd0042149c37f846d014a2ef4105852d2b5619041354095804219b2026c09500320154026825104ba2ae400a81eb04ce045c008839500c21bfc07b82c3066a04cc340872f0dce1d9c9a2404d809a01541ce8061002e0cf400a801100421bfc0f5962f03da08641f6857708e602cc29387b91e4902ce0ec812f04c6068204ac01700220064250804d012a018419e8055061e0084346852701d626fc4f98a07020627ac07780b324a5040e00a80210dfe1fc2075c01504ba278c51989fb01d627c43218f7a81d72674059c731245502560088a0904ba28da026c011072a018418780210a42108c0038095069e1bf412e938d057a0b540cb84cf009a278a04ac011072a) (q (ReplayFast.packedGroup 6 0x7a492c83610c525254827400b800a0d4427b94e3208e38ac1b0867509f6012a002c03500be14b46de803500be005c27e805b0e0243a403b807d04160034094808924c20de4002837b28921534005800f08b62fe409483c3002e0e0c15380870b1e0f3c821408980ee017c00b807d04160224060805e801b017c01a801700ee01f4105800d190e101ca2f803c801b017c27e805b06f200141bd854b0a9a003400783d708b6393c6b483eb1ccd01f603b80911c3e025402d90e9013a01f49cf825d00b643a44c28477012e029c4bc94db23c635aa04ec0770122387c02f809500b6027c843898508ee53149cf4091812a016c87483c3010e04a42c7800108ee029c1b58ff323c63772044c017186101de215803480bf022402f805b00ee47bc17c85c30b8a3aaa03bc0890e0201dc04883890b8a3c9406f8215018d024602f8077011243a422a823080ef017c03082b50112017c87480770712115410940778112017c01a870103de01dc75d4089802e017c030805b0e0243a436686cb23f63d5433d85790aea063c0558f5280bf005c02f8701198e14d40db805b011205ec048944906f20dec8a985270a9a003c22d84ad013902460488034813b149c792808981120ad402fc05f015e0912043d36f1169017e3809591006a1c0404382bb01fe1b1402f809d014a007c0bc85d6814b1c0408d8000813b021c15d80ff0e021b1402f805b0a4e55bc0f5809d06f6003497c85830821027615d80ff10620b7400040878c8607ac0c040758b2a033202dc3f1010e000402d8507013a01d400b816b2abe1c0429a81b7010e00848749083014e261486a82bb025647ec83480411b890276043805b0c460084283803521d242dc971837d002e02742038001014e029204ecda7014e0002048c80d080e1202043c05b00420ad2042c387021101d600c80a900b600849cc81eb01f9016e2838701002e43a4700801721d2141c01a842b0e0214d40db86c50cf619f48a9912b00b601d4b4c84af0732111c2bb8377255d01d6095841107ae29546b9849080b7152438785850b1629542084035802e2c1cb1b8091006a4b7c043911e806b2c1c04890e92c6e01d400b805b006a11dc00082eb013a05ec88f8385217e34e4042409da1d204347d88462806b2c1c048870121d258dc3128017006a0e14a098387223d00d6583809121d2005c086840d006a02c404e83c280b7016c04a40b1831a0d4a04ec10d06a6107c1e6818c80b72c1c874810d08c239c400a82e703f60064058809d2c6e0184357865106e2189400b87010d1a18ec9bd8d0704a23764781860d15ea016c08e80bb1ab902c68748b07021a005c0b4846126f502760888060812343a400b826f01220e9c0304091a1d2005c5839637012209bc08680b104160b5c9d9809d000102c603a83c8812358dc03a83c9012102161b0824704ca08e41b68e57046501d68748085073a2c1c08686252c6e02c4055838d070e061c03a8229012a007c00081fb1fae0c1404e8aac81630214b1b90e9160e04340588fd7003e08441aa40b1810a58dc8748b07021a005c663801f010e3fa2042c01721d2054c5838b4d04dd007e00f8e310cda00046fc96931169007e011801f010a02c41df93e6816358842ed8252810b007c0008205003219b445a8023010a00040fe820503c61d3484c839d0962027c05896212656195c051901107de0ef49d940b1804602140fe8369077e522c1ee80b10cae028a058d04d203a11c423583852075007e0118085003200040fe820503c61d3484c87510fe60e7495d80c901aa027c013904d004612c400081fd010a00640f187510fe61d3484c839d257603247f983bf29164f9c1ee83f30162407400f8073005a014206ac001040a3c5a064c39d0146195c85592808147008c1ce904f0bb64cac80883bb1fed027e1a58e6c811b37fc71f408192c2107c05f402d805a064c0404039807200440ea801700f2027c05180d501924a643819607011a567c0c985b701d50356227820d03aa035404685091f6e48040058ef081ab08347168311042a040a051c09f002e00e400880d50322028a06ad29701930c6407e40a38022083428492db0491027e00881eb089d0236046825d050a03ec130408d933e03ec0b4407982162dba01cc01100f225ec5ef844f041a07540f5803901462df410b81ed179a027c6cd8fb704820232051c01112f601e40e38bdf089e08340ea815b03d62df408b8039013e053494b842f0de618e476394f501e226fc0cc409f8b6e1034215803d18b6581c21740398022113c0f6820d042e07ac5be807912f62f7c0ea84ff0b6e1034215803d0fd2316c87f842f009e028ca1383d5042200e2048c0870d7a024428384850191024601e80912892021c06a80f907be008435986a728920b84b0490e9071a0e6c0768153013e342a07cc0d50122512487480870d7a0eac1d880f902a62b241ee8d2681f30354a2486bd010e373a06ad4490d7a021cab140cd87b2022a048c09125d6021c35e80c98866558a048c0870d7a10cc6e9901307d640b2043c6b30d8216dc066809125d610ec04381ac812316dc01086b30d82033406080870d4e1af426785ff01aa0c34b138631081e041411e8dd301f202dc250809108b2163c064915e820b006422040f98c62133c11e8dd3016e11a40488123085a) (ReplayFast.packedGroup 6 0x1d40f3845f003e05ec04080ff00fa18a2040cda507fa094a00fc00d073a00646208075180a1d3484c81e708be002c000801f052a03fc3148651010214ec736408180160a5401194c880eb01d40bd808080eb0034620808100ea008c001808704a245940f592dc810f008c785407d96ca199433183010dcd01d6011807d00ea0942040c00b00020a5471d4075842201d203ec00b011a176c72082a1209d01de70a800a8083002c8068000801b331c02082c700fa005c005817d001a01dc2ed939f000101fe644800a80fb10f438582c700f3331c02a403580ce576407090e4801b000421e801700160a5403c8703091e19bc0068035045d01e62198149049901de80d8e2280eb02f4090401180220a6c7124011841e38b2001c01500ea00440e983c10006032c222813b1986002a03ac00304ba022a008c3c1000a002c008800301161bec09d835912160bb4047822a80d306d40d480d314560a9202fc35b094101666d8800a80af02f438192970411014e029800080ab0004102800a809b018437f833d2c5d012e3558dfa800f015c02c80068007005400182db0395000e045804d00be012c5418005151204ec02a8003150216ec27f8389208d000e045804b1506001454485bb00aa04ec026805f0712000c53e8509208d000e0258a83123a0014544804d01a2022c30180032c2229fa02ac13b00962a0c0028a8900be013404580d10de60bcc4d581c1084216ec02a85bb000a0e24328800b0c0a413c31484fb12c50156540833919d1012e02a89ab0022012c02f82151de90156034804b02b607c2025c08b05e6073c0348a6d00aa012c034c21500bf00645204055802201f4544404b94da022c02582f2809b0134544801100322904034804d1512001454182f301a219442e4808b002226ac00c8a410de63f0419e836314d9013600b808b01a219442e481a480971be41b189aa8077194403a4035a566024caa8401b80160b1c21e801b0a2e05f200dc0f71d4634347c9400da0ee59fa003c00d015a00ec01a81bd078e012c1b381e517aa1f7c3b88007003608541468315237100ee002828506ce16ec025803b04f1012e003801b006a06f426b84e303ca00141424007801a012c1428215051a00d40de8005078e07941b3841b09da2f5400387e106da002c39d9118800f00140f28007006a06f420080ad00160e44898404b806a06f41b385bb09ee00ee1b386ed006a06f410a94fb051900d61b3800b006a07940088285001a02b42248327042a01f41464035800a0a1400580ad064e09e41e0803b003601341b6803509b61824146907d103e1dc4915804a80770f0413c803b009a0db201dc4ff000a0a140058609252e00ea026c215051a0014142800b2532075c515804b83d6078201dc36708be1a3431484ff002e077201ac215001b0064154400b8076003412e804b009a00d4006800b000a2dbc4f1832d00aa1e0c3c387cf0e82023c27b92ab12d204c409f8143166205a45b1868909f6026c2648b5f086a4a34b0588b480ab002c0028b6f009a278c19686f1001a07341ab800f0765012e0258952809b0034026825d12a50136026800b006a10ac8d588b507f6584400681cd287202e412e846316be085403f8162809b002c0028078809709740064035801a0974006803d006a22d44a98055009601dc0c4404b92a6003402a8f67001600145b7804b13c6075403b8309081604543c187810e661e9c3ff959701e201342ff860302d21424952849724b20e0c1b4841307690136005800516de00340e6805f009a05a404d815f16c501de005800516de0cac03f8215016d017e36b9348809b002c00284f116dd012e4a98f67001600145b794e3065a50540b483090f0e026c08b877d16c62c94aca916e806b00d4045800f12a600f40068055006a022c0008251001600145b786f105ce0854592807f28d100d612b800d807608b4006825905f5003601a800b045a00141a880170b7600340f4840909ee01dc026804b09f607ac05f8f8a801b002c0028351001a4a641b084f1007602e44ac804b00be01de005822d000a0d442dd803b0616072433a90b303d602fa026c00b000a118408681f702b100d615e800b007600141a8804d03d250543c087ff081202e411684f7234e00d2026c00b001a4a641b082bd001600ec18581c9045a00141a884f10b7602e410a835d0cee483a01ac21506b900361c8800101e60baa005c03500160e4403b804d03ee003203bc00b057a00d404a8390801b00d41a8800d025e07a40e2835d0cee0c8406d400b806a0034005812f007602041a8939100ee07a2040c03b006a0034005812f002207dc0f4835d062a10fca29407780ee013601a804d01020d72026c2150099020601a812f009a00ec0e880f506a2003418b807d8cee036a03bc8b5006a0134006800b025e0c2c01d93c100220d4402fc21501dd016e311861b254d013601d800d003209741624035801a097401d400d886200ec097822d04ae022c007800d2719003e0f58960801b07dc18d400b883e002c45a8413001a0d8421880050ca646ac1a8803b099e13ec1b88409009616ec33a90b3002a07ac040400d801a0d440028430801b117c00588b5001a008c209843123560f34026400d882e0d0a005c41f086200141a88413002e16ec01d800506a2194418583910016)))) (q (q (ReplayFast.packedGroup 6 0x19e83582b500010196002824880c700fc0b44019871230c4663801880bf06bc02283fd1cf9016602a81688007000ca8c40578006019202ac0031bb10146001882e8093000c46740458006356a021c0032c4500fe00193c8806f000c747403580063af2017c00319f900ae0018eae8053000c76740279fba4c4c3fd803701c6290c2a48fed0735008e0018ede803b000c1fa8eee8023000c00883d1003a0ec4669846519f500760018d128023000c6fb8ecd08ca3b42006c0030d2a1a5a004c00907ee000c77040099b02000e004800300460024001800b003a00340ff8201002201ac6824019819e101c0d6401183fe080401f4007800e000a004c03500160044004801d1bd23f04035802a802302f400581fb0012009c02181190032002c00e800d16c200440178029009230141d780450e9a079c2ed909908be081c29d868d0ca218a2021c0bd003a020c021806b050d010e02482990089009e013811900160024021404985063f3a022c01d1e1a0a6c7094043803a51da013c009017a002c00e811f008601ac015802680870024006811f017a002c00e8b610532089404c9436801305ec004800d017a033c66081ac801305ec004806b001a010c06c94372bce015a021c009006e001605e8ef1249e42940d5800503b10026005800903d607bc7fc82ea801302f40bd801d2d0a39f4738828b0012357201fc01d001a04f2017c01d001a347414d828319a900aea74801d808e010c0068213001600740898fb126160e94156821525b900760058043005e003410980bd0032092400e8575212a0114242802b033a049413c401d803200bc0068213017a010c12480b7001600fc7e08049006e00744f240498bb6097a021c02f001a084c024805102f6010a028d02304aa039a024c00d05fe084a021c00d0426002c02180d904f20014059820d1ac209b2021c02f001a084c2fd82ad017a459410c90db04e21534072906707da0d1c4bf849105f900ee138930704e500be006802f0016010c01d806b009235f414d82f68093000c021803b001a07ac96e821501b200142eb80488077002c017800d007635f414e8b4e8077000c00c802f03f607ac0f6803b244a0884096403b801600ec005805903ce2252022d24500c2591a01dc00d0d5652cc3d1402f805e00ec912879720f201140c88215091a119c136403b855a07ac01d4045870200be0178043204606e2021c0350077003478e8002806b0034109402f805e05ec02a402f803200bc02a80bd001a00ec01a80cf03f6441a01dc00d04960ff43c840358102079a017c055017a17ec2498bbd1e1605a2016c03b01a1008e0fe8000801b003408c802c801b0034005802328ed00b6006800b005a00bc035801700020a3c03984b4805f008c006800b05de02f412480d9000a0114024402d804600340059063017a092401f8fc1004f0a64827828b1e19008e0068019001631040138023005e2794035801708be122c016839d0002079c1478f9f00863f0414c85db006a022a021c24905323f02016c44d004e008c01789e50912122c00b8d030046005c0068249004e4b2c83c90bf005e2794245803d053204ac69240238046009c00680430032002c039829b01420efc9bd80b700e24bac0168e6e8087008c585802680570924112829901d1008e005800d00463f0414d8e6c8047002c00682b100860004011839d00323104028805f0bb6018c0158c0503ce1d3484c853b043e194403d40638086008c005800d056200040288e3a80bf010c0118e6e80a300340058c41053601d47e140458046002c00682b10002006412480a901b201b4033800519ba083402f82788087010c028803d008a517a028c03d001a002c14d8ec3008b01141c54043802e0034124804301b200140244043801a002c1588000804f01e401780e113ca01e41648017001a010c005401f9f62002a006c00d003e0544163401f803e05ec013404187fe00849f84027801a007c02080770142002c03e839d077e0eec013807f1cf20144031407f81424dec620856300fe35ac6ab83f70e9a57b4723407f9ae2397c9b48e4a804f02840058289004e36540048f3c804f002c1448027003231042b18d470e9a426403a8f27265e3c6a03ec00d1616010203bc0a101ce03fc5b2899b20ee4b7421e83bf0ca605ec8b280d88083007c00680a10016010473e96851ce20a2c03b817b1ab901de005828b0011010600f800d00ee0efc050800b188201f40204077803e05ec03b407d818a0a849bd4077801a00c4050800b06f64b8c00e854d22ca10f413b401f8016000413e82951c1a00340058001040a0a5407f899b16160efc00f802d9cb60fcc735401f80160a540508e6e801b0064620800d073a00b4017807700d6007c0f3845f277a2d4a00fc01f005a01dc0358f69001501de016800d073a0064620807703ce117c017810f249e043203bc01f00ed00b60068023005a0e7400f807f0032002c620807d03ce117c043808b002a04eca548c2e810f0844016407d8016310477e8d0100eb176c020c211011500b600f800d0046002c000817d008209f414a83fd094a0fe46ae802d1c1d007e663800d003e0384338802f13ca008c000807520f25af406b4075804615bc0058297188200641ce845f03ce370c51c874d2132028c800401f801a008c1ce80191882) (q (ReplayFast.packedGroup 4 0x4c00b80090426113412440138012002c00b8213087a0b1c0f5821512c209c400d94c90bb609fc01b400f842a09c2004c067001e004c00c8009009e279406180dd200e0434078800100de41040214019801e013c00c86cf01090066033800f002619b424480090712315a009c00f0012004c08680330712020c9de8c568027003c08c8067008e003c004838900d615dc0278ffd1de200640098d9a80331d5c10c9428801f003c0338015071200040f5803f12c1003e00c800b00ce003c00a82e702f6085496e9476801f003c00480570712018a007c0670012002c1c4800f1fa2331c616401980120062007c01505ce124c746817b0f2e017a004c06700120aac03380090712046400a804f00c900260048067002a0e24000817927ce003a004c389001200ac03380610016007c01085751a5618b2010c01d00961cdc2ed85fb00b1007e03380150012013400f400980ce002c00a82e70712011400483bf006247449f381692dc60152004c0450012019c33280210aea309a004c17b0016019c00a804505ce0e24004916505f901166638067002a0114026c1ef1fa10116033800b002a0e240bd82e7008a0cec00485fb2c6a0e7c248969112fd0116033817b0016005417383890012013411b40099c9a39f40d08045001216d470583b91be5) (ReplayFast.packedGroup 3 0xac01c8509001a007200cc009007a01440018009007a00940244003802a002401e80010032007c001812b099a003e0048017055a45940078273007617d4223401f8422005200dc009087a32240ed81008033002400b803d1982012200ac009042608d41098009089a00240058017007a012420387a8802700a401183ab0069000600a8009007a000400480130006059423a9313253202d2009c0090002004c013804f042e3d6a000c0190006004c000800b05ce00240958585042a0e7c7fc8c888033004c000800b05ce02f4004843d006200649b091de80330024644827104ea45942a690b68027014410880018002))) (q (ReplayFast.packedGroup 2 0x24005801700064f9c01e80010492003c2ee8041002a34dc69c8011025605a485f821500b601a200ac0091615003e00680130006002c004803d002a34dc78f800f02550056005800d0036004e0058009042600345858052801b002400180130079000e004800b002e00540018019255205248f1817b063e) (q (ReplayFast.packedGroup 1 0xe004803d005a000600180170492046400040038002000c027821304820012001c009058d0006004800b0026003400092a919120f847d84001801a) (ReplayFast.packedGroup 0 0x5c000803f04a100060018001001200f402e8007005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36112 : (runProg 6 (evenMask 217) (s36112,get4 s36112 0) p36112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u103 (R u87 (R u79 Z346 79) 87) 103)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have u119 := (R u127 (R u103 (R u87 Z2852 87) 103) 127)
  have u85 := (R (R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95) u119 119)
  have u83 := (R (R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95) u119 119)
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s36112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R Z7767 u116 116),(R u1 Z3 1)⟩,⟨(R u24 Z983 24),(R Z5138 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1945 38),(R Z5786 u120 120),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2966,Z7095,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z227 65),Z4778,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R Z5263 u96 96),Z1292,Z1292⟩,⟨Z2171,(R (R Z6475 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R Z7216 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z483,(R (R Z4907 u76 76) u90 90),Z483,Z483⟩,⟨Z1480,Z5401,Z1480,Z1480⟩,⟨Z2380,(R Z6763 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3293 127),Z7578,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,(R Z5017 u76 76),Z708,Z708⟩,⟨(R Z1763 u102 102),Z5613,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z7677,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R (R Z7811 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u87 (R u85 Z1063 85) 87),Z5174,(R u87 (R u85 Z1063 85) 87),(R u87 (R u85 Z1063 85) 87)⟩,⟨Z2047,(R Z5857 u120 120),Z2047,Z2047⟩,⟨Z3005,Z7114,Z3005,Z3005⟩⟩,⟨⟨Z287,Z4797,Z287,Z287⟩,⟨Z1308,Z5302,Z1308,Z1308⟩,⟨Z2229,Z6579,Z2229,Z2229⟩,⟨Z3202,(R (R Z7235 u82 82) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z551 79),(R Z4930 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R Z5515 u90 90),Z1510,Z1510⟩,⟨Z2454,(R Z6836 u116 116),Z2454,Z2454⟩,⟨Z3375,Z7611,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),(R Z5056 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z5668,Z1821,Z1821⟩,⟨Z2700,Z6978,Z2700,Z2700⟩,⟨Z3651,Z7696,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4680,Z7839,(R u65 Z116 65)⟩,⟨(R u85 Z1110 85),(R Z5197 u96 96),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z2109,(R (R Z6009 u44 44) u108 108),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z7135,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,Z4839,Z375,Z375⟩,⟨Z1396,(R Z5335 u90 90),Z1396,Z1396⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,⟨Z3222,(R Z7255 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),(R Z4950 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1546,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1546,Z1546⟩,⟨(R u49 Z2514 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z7632,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),Z5076,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5714 u96 96) u120 120),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2775,Z6999,Z2775,Z2775⟩,⟨Z3703,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z167,Z4751,Z167,Z167⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R Z5232 u90 90) u120 120),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2141,Z6131,Z2141,Z2141⟩,⟨(R Z3097 u44 44),Z7157,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5362,Z1412,Z1412⟩,⟨(R u38 Z2357 38),(R (R Z6743 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z4988 u76 76) u120 120),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6891,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z7651,Z3553,Z3553⟩⟩,⟨⟨Z885,(R Z5111 u90 90),Z885,Z885⟩,⟨(R u38 Z1929 38),(R Z5752 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u24 Z2878 24),(R (R Z7030 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3759,Z7748,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R (R Z7782 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u24 Z987 24),(R Z5144 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R Z5840 u120 120),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨Z2984,Z7099,Z2984,Z2984⟩⟩,⟨⟨Z247,Z4782,Z247,Z247⟩,⟨Z1296,(R Z5267 u96 96),Z1296,Z1296⟩,⟨Z2181,Z6511,Z2181,Z2181⟩,⟨(R u127 Z3166 127),(R Z7220 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4914 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u85 Z1491 85),(R Z5405 u120 120),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2387,Z6818,Z2387,Z2387⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩,⟨⟨Z712,(R Z5038 u76 76),Z712,Z712⟩,⟨(R Z1787 u39 39),(R Z5635 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2655,(R Z6916 u82 82),Z2655,Z2655⟩,⟨Z3619,(R (R Z7681 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R (R Z7823 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1076,Z5178,Z1076,Z1076⟩,⟨(R Z2055 u39 39),(R Z5863 u120 120),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z3014 u90 90),Z7118,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4815 u90 90) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1364,(R Z5307 u120 120),Z1364,Z1364⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6611 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3210,(R Z7239 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z562 u76 76),(R Z4935 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1514,(R (R Z5521 u90 90) u96 96),Z1514,Z1514⟩,⟨Z2478,Z6841,Z2478,Z2478⟩,⟨Z3417,Z7617,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),Z5061,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5689,Z1828,Z1828⟩,⟨(R u113 (R u85 Z2733 85) 113),Z6982,(R u113 (R u85 Z2733 85) 113),(R u113 (R u85 Z2733 85) 113)⟩,⟨Z3656,(R Z7702 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4737 u76 76) u90 90),(R (R Z7845 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5203,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2115,Z6023,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z397,(R Z4852 u96 96),Z397,Z397⟩,⟨Z1400,(R Z5339 u90 90),Z1400,Z1400⟩,⟨(R Z2344 u111 111),Z6722,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3226,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u96 96),(R Z5547 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z7639,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),Z5082,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5735 u96 96) u120 120),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2801 u120 120),(R (R Z7011 u44 44) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3710,Z7728,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z179,Z4758,Z179,Z179⟩,⟨Z1260,(R Z5244 u120 120),Z1260,Z1260⟩,⟨Z2145,(R (R Z6151 u44 44) u108 108),Z2145,Z2145⟩,⟨(R Z3119 u116 116),Z7162,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4889,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5368 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2361,Z6747,Z2361,Z2361⟩,⟨Z3264,(R Z7289 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z692,(R (R Z4999 u76 76) u120 120),Z692,Z692⟩,⟨Z1712,(R Z5582 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6895,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3574,Z7658,Z3574,Z3574⟩⟩,⟨⟨Z889,Z5115,Z889,Z889⟩,⟨(R u38 Z1933 38),Z5772,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R Z7034 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,Z7752,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R (R Z7790 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u83 Z1004 83),Z5150,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119),Z5848,(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119)⟩,⟨Z2989,(R Z7104 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u38 Z263 38),Z4787,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1300,Z5276,Z1300,Z1300⟩,⟨(R Z2185 u108 108),Z6535,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3184,(R Z7225 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4918 u76 76) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1501,(R Z5412 u120 120),Z1501,Z1501⟩,⟨(R Z2396 u102 102),Z6825,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3325,(R (R Z7592 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z716,(R Z5043 u76 76),Z716,Z716⟩,⟨(R u103 Z1797 103),(R Z5653 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,(R (R Z6966 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3637,(R Z7686 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,Z7828,(R u65 Z65 65)⟩,⟨(R u24 Z1090 24),Z5183,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2074,(R Z5870 u120 120),Z2074,Z2074⟩,⟨Z3018,Z7126,Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4822 u90 90),Z353,Z353⟩,⟨(R u83 Z1375 83),(R Z5311 u120 120),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R Z2241 u111 111),Z6659,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3214,(R Z7244 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4940 u76 76),Z579,Z579⟩,⟨Z1518,(R (R Z5529 u90 90) u120 120),Z1518,Z1518⟩,⟨(R (R Z2501 u108 108) u111 111),Z6847,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3433,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z737 15),Z5067,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1837,Z5694,Z1837,Z1837⟩,⟨Z2753,Z6988,Z2753,Z2753⟩,⟨Z3675,Z7711,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z150,(R Z4741 u76 76),(R Z7849 u116 116),Z150⟩,⟨(R u24 Z1196 24),Z5207,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2125,Z6071,Z2125,Z2125⟩,⟨Z3071,(R (R Z7147 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z403 u71 71) u88 88),(R Z4857 u96 96),(R (R Z403 u71 71) u88 88),(R (R Z403 u71 71) u88 88)⟩,⟨Z1404,Z5346,Z1404,Z1404⟩,⟨Z2349,Z6729,Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R Z7274 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4975 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5566 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z768 15),Z5086,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1897 u39 39),(R Z5739 u96 96),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7016,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3722,Z7734,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4766,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5251,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2155,(R Z6195 u82 82),Z2155,Z2155⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7166 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z459,Z4894,Z459,Z459⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5372 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2365 38),(R Z6754 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3268 63),Z7567,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z696,(R (R Z5006 u76 76) u96 96),Z696,Z696⟩,⟨Z1752,(R Z5586 u90 90),Z1752,Z1752⟩,⟨(R u113 Z2572 113),Z6899,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,Z7665,Z3589,Z3589⟩⟩,⟨⟨(R u83 Z951 83),(R Z5124 u120 120),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u38 Z1937 38),(R Z5776 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),(R Z7043 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,(R (R Z7759 u44 44) u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z7801,Z35⟩,⟨(R u87 (R u85 Z1053 85) 87),(R Z5154 u120 120),(R u87 (R u85 Z1053 85) 87),(R u87 (R u85 Z1053 85) 87)⟩,⟨(R u38 Z2043 38),Z5853,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2994,Z7108,Z2994,Z2994⟩⟩,⟨⟨Z276,Z4793,Z276,Z276⟩,⟨Z1304,Z5297,Z1304,Z1304⟩,⟨Z2189,(R (R Z6551 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3198,(R Z7229 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4923 u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1505,(R Z5416 u120 120),Z1505,Z1505⟩,⟨(R Z2400 u102 102),Z6830,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3351,(R (R Z7600 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z720,(R (R Z5051 u76 76) u120 120),Z720,Z720⟩,⟨(R u103 Z1809 103),(R (R Z5660 u96 96) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,Z6972,Z2670,Z2670⟩,⟨Z3644,(R (R Z7692 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4379 u90 90) u96 96),(R (R Z7833 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z1094,Z5189,Z1094,Z1094⟩,⟨Z2104,(R Z5963 u82 82),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z7131,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R Z4827 u96 96),Z366,Z366⟩,⟨(R u83 Z1387 83),(R (R Z5329 u90 90) u96 96),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2319,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2319,Z2319⟩,⟨Z3218,(R Z7249 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R Z589 u44 44),(R Z4946 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1526,(R (R Z5535 u90 90) u96 96),Z1526,Z1526⟩,⟨(R (R Z2505 u108 108) u111 111),(R Z6853 u116 116),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3451,Z7628,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),Z5071,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1845,(R Z5710 u96 96),Z1845,Z1845⟩,⟨(R u38 Z2765 38),Z6994,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3696,Z7716,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z161,(R Z4747 u76 76),Z161,Z161⟩,⟨(R u24 Z1200 24),(R Z5225 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2133,(R Z6091 u116 116),Z2133,Z2133⟩,⟨(R Z3092 u44 44),Z7152,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,Z5351,Z1408,Z1408⟩,⟨(R u38 Z2353 38),Z6737,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3239 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,(R (R Z4980 u76 76) u96 96),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5571 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6882 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3531,(R (R Z7647 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5104 u90 90) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1925 38),(R Z5748 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2871,Z7020,Z2871,Z2871⟩,⟨Z3746,(R (R Z7743 u44 44) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4772,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1287 u81 81),Z5257,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2167,(R Z6219 u82 82),Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R Z7170 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4902 u120 120),Z472,Z472⟩,⟨Z1470,Z5380,Z1470,Z1470⟩,⟨Z2371,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2371,Z2371⟩,⟨(R u63 Z3272 63),Z7574,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z704,(R (R Z5010 u76 76) u96 96),Z704,Z704⟩,⟨(R Z1759 u102 102),(R (R Z5605 u96 96) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2594,(R Z6906 u82 82),Z2594,Z2594⟩,⟨Z3596,Z7671,Z3596,Z3596⟩⟩,⟨⟨(R u83 (R Z967 u81 81) 83),Z5134,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u38 Z1941 38),Z5782,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3799,(R Z7763 u116 116),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7768,(R u1 Z5 1)⟩,⟨Z984,(R Z5141 u96 96),Z984,Z984⟩,⟨(R u38 Z1948 38),(R Z5787 u120 120),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2977,Z7096,Z2977,Z2977⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4779,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1293,(R Z5264 u96 96),Z1293,Z1293⟩,⟨Z2172,Z6487,Z2172,Z2172⟩,⟨(R u127 Z3162 127),(R Z7217 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R Z4908 u76 76),Z484,Z484⟩,⟨(R u85 Z1481 85),Z5402,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2381,(R (R Z6813 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3296 127),Z7580,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z709,(R (R Z5018 u76 76) u120 120),Z709,Z709⟩,⟨Z1765,(R Z5614 u120 120),Z1765,Z1765⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z6913 u82 82),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3616,(R (R Z7678 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7813,(R u1 Z40 1)⟩,⟨(R u87 (R u85 Z1064 85) 87),(R Z5175 u120 120),(R u87 (R u85 Z1064 85) 87),(R u87 (R u85 Z1064 85) 87)⟩,⟨Z2048,Z5858,Z2048,Z2048⟩,⟨Z3008,(R Z7115 u116 116),Z3008,Z3008⟩⟩,⟨⟨Z290,Z4798,Z290,Z290⟩,⟨Z1311,Z5303,Z1311,Z1311⟩,⟨Z2230,(R (R Z6583 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3203,(R Z7236 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),(R Z4931 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1511,(R Z5517 u90 90),Z1511,Z1511⟩,⟨(R Z2475 u44 44),Z6838,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3378,(R (R Z7613 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),Z5057,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R Z5669 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R Z6979 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3652,Z7698,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4733 u76 76),(R Z7840 u116 116),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u85 Z1111 85),Z5198,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z2110,(R (R Z6011 u44 44) u108 108),Z2110,Z2110⟩,⟨(R u127 Z3051 127),Z7136,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,(R Z4846 u120 120),Z390,Z390⟩,⟨Z1397,(R Z5336 u90 90),Z1397,Z1397⟩,⟨Z2338,(R Z6714 u82 82),Z2338,Z2338⟩,⟨Z3223,(R Z7256 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z622 15),(R Z4951 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5540 u90 90) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7633,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),(R Z5077 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1867 u116 116),(R Z5715 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2788,Z7000,Z2788,Z2788⟩,⟨Z3704,(R (R Z7725 u44 44) u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z173,Z4752,Z173,Z173⟩,⟨Z1235,(R Z5233 u90 90),Z1235,Z1235⟩,⟨Z2142,Z6135,Z2142,Z2142⟩,⟨Z3101,(R (R Z7158 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),(R Z4886 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5363 u96 96),Z1413,Z1413⟩,⟨Z2358,Z6744,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R Z4989 u76 76),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5578 u90 90) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z6892,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,Z7653,Z3560,Z3560⟩⟩,⟨⟨Z886,(R (R Z5112 u90 90) u120 120),Z886,Z886⟩,⟨(R u38 Z1930 38),Z5768,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2880,(R Z7031 u116 116),Z2880,Z2880⟩,⟨Z3760,(R (R Z7749 u44 44) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R (R Z7787 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z988 24),(R (R Z5145 u96 96) u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u111 111),Z5843,(R (R u103 (R Z2025 u71 71) 103) u111 111),(R (R u103 (R Z2025 u71 71) 103) u111 111)⟩,⟨Z2986,Z7100,Z2986,Z2986⟩⟩,⟨⟨(R u38 Z251 38),Z4783,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1297,Z5270,Z1297,Z1297⟩,⟨Z2182,(R (R Z6515 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3175,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z507 u76 76),(R Z4915 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u85 Z1493 85),Z5408,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2390,Z6819,Z2390,Z2390⟩,⟨Z3320,(R Z7585 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z713,(R (R Z5039 u76 76) u120 120),Z713,Z713⟩,⟨(R Z1788 u39 39),Z5639,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2656,Z6959,Z2656,Z2656⟩,⟨Z3620,Z7683,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R (R Z7824 u44 44) u108 108) u116 116),(R u1 Z45 1)⟩,⟨(R u24 Z1087 24),Z5179,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u103 Z2061 103),Z5864,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3015 u90 90),Z7121,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4816 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1366 u19 19),Z5308,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6615,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3211,(R Z7240 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z567,(R Z4936 u76 76),Z567,Z567⟩,⟨Z1515,(R Z5522 u90 90),Z1515,Z1515⟩,⟨(R Z2479 u44 44),(R (R Z6843 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3418,(R (R Z7618 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z733 15),(R Z5062 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1830,(R Z5690 u120 120),Z1830,Z1830⟩,⟨(R u113 Z2743 113),Z6984,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3660,(R (R Z7707 u44 44) u108 108),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4738 u76 76),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u24 Z1193 24),Z5204,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2116,Z6031,Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z7143,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),(R Z4853 u96 96),(R (R Z400 u71 71) u88 88),(R (R Z400 u71 71) u88 88)⟩,⟨Z1401,(R Z5341 u96 96),Z1401,Z1401⟩,⟨(R Z2345 u111 111),Z6723,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3227,(R Z7270 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4969 u76 76) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),(R (R Z5548 u90 90) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z7640 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z765 15),Z5083,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z5736 u96 96),Z1871,Z1871⟩,⟨(R (R Z2802 u102 102) u120 120),Z7012,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3716,Z7729,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z180,Z4761,Z180,Z180⟩,⟨Z1273,Z5245,Z1273,Z1273⟩,⟨Z2146,Z6155,Z2146,Z2146⟩,⟨(R Z3120 u108 108),(R (R Z7163 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4890,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5369 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2362 38),(R Z6751 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R Z5000 u76 76),Z693,Z693⟩,⟨(R u38 Z1723 38),(R Z5583 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2549 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R (R Z7662 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u87 (R u83 Z948 83) 87),(R Z5116 u96 96),(R u87 (R u83 Z948 83) 87),(R u87 (R u83 Z948 83) 87)⟩,⟨(R u38 Z1934 38),Z5773,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),(R Z7040 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3764,(R (R Z7754 u44 44) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7798 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5151,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨Z2990,Z7105,Z2990,Z2990⟩⟩,⟨⟨(R u38 Z267 38),(R Z4788 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1301,Z5294,Z1301,Z1301⟩,⟨(R Z2186 u108 108),Z6539,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,(R Z7226 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4919 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1502,Z5413,Z1502,Z1502⟩,⟨Z2397,(R Z6826 u116 116),Z2397,Z2397⟩,⟨Z3326,(R Z7594 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z717,(R Z5047 u76 76),Z717,Z717⟩,⟨(R u103 Z1798 103),(R Z5656 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2666,Z6967,Z2666,Z2666⟩,⟨Z3639,Z7687,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7830 u116 116),(R u65 Z66 65)⟩,⟨(R u24 Z1091 24),(R Z5184 u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5872 u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u63 Z3019 63),Z7127,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4823 u90 90) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u83 Z1376 83),Z5312,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2295,(R Z6663 u116 116),Z2295,Z2295⟩,⟨Z3215,(R (R Z7245 u82 82) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z586,(R (R Z4941 u76 76) u96 96),Z586,Z586⟩,⟨Z1519,(R Z5530 u90 90),Z1519,Z1519⟩,⟨(R (R Z2502 u108 108) u111 111),Z6848,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3434,(R (R Z7625 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),Z5068,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1839 u44 44),(R Z5702 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u38 Z2756 38),Z6990,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3690,(R (R Z7713 u44 44) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z158,(R Z4744 u76 76),Z7851,Z158⟩,⟨(R u24 Z1197 24),(R Z5222 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2128,Z6079,Z2128,Z2128⟩,⟨Z3073,Z7148,Z3073,Z3073⟩⟩,⟨⟨(R (R Z404 u71 71) u88 88),(R Z4858 u96 96),(R (R Z404 u71 71) u88 88),(R (R Z404 u71 71) u88 88)⟩,⟨Z1405,Z5348,Z1405,Z1405⟩,⟨(R u38 Z2350 38),(R Z6731 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3233 63),(R (R Z7275 u82 82) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5568 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6879,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7644,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z786 79),Z5087,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u103 Z1911 103),(R Z5743 u96 96),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u63 Z2811 63),(R (R Z7017 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,(R (R Z7736 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4767,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5254,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2156,(R Z6203 u82 82),Z2156,Z2156⟩,⟨Z3124,(R Z7167 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z460,(R Z4895 u120 120),Z460,Z460⟩,⟨Z1447,Z5375,Z1447,Z1447⟩,⟨(R u38 Z2366 38),(R Z6756 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),Z7568,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z697,(R (R Z5007 u76 76) u96 96),Z697,Z697⟩,⟨Z1753,(R Z5598 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2573 113),Z6900,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3591,Z7666,Z3591,Z3591⟩⟩,⟨⟨(R u87 (R u83 Z960 83) 87),(R Z5127 u96 96),(R u87 (R u83 Z960 83) 87),(R u87 (R u83 Z960 83) 87)⟩,⟨(R u38 Z1938 38),Z5779,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2952 113),(R Z7044 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R (R Z7808 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u85 Z1057 85),Z5155,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨(R u38 Z2044 38),(R Z5854 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2997,Z7111,Z2997,Z2997⟩⟩,⟨⟨Z281,Z4794,Z281,Z281⟩,⟨Z1305,Z5298,Z1305,Z1305⟩,⟨(R Z2211 u44 44),Z6555,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3199,(R Z7231 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z525 15),(R Z4924 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1506,(R (R Z5510 u90 90) u96 96),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6832,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7603,Z3352,Z3352⟩⟩,⟨⟨Z721,(R Z5052 u76 76),Z721,Z721⟩,⟨Z1815,(R Z5661 u96 96),Z1815,Z1815⟩,⟨Z2671,Z6974,Z2671,Z2671⟩,⟨Z3645,Z7693,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4393 u90 90),(R (R (R Z7834 u44 44) u108 108) u116 116),Z88⟩,⟨Z1095,(R Z5190 u120 120),Z1095,Z1095⟩,⟨Z2105,Z5991,Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z369 24),Z4828,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1390 u95 95),(R Z5330 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2326,(R (R Z6683 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3219,(R Z7250 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z590 u44 44),(R Z4947 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1534,(R (R Z5536 u90 90) u96 96),Z1534,Z1534⟩,⟨(R u49 Z2509 49),(R (R Z6858 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,Z7629,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u95 95) u111 111),Z5072,(R (R (R u79 (R Z757 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z757 u71 71) 79) u95 95) u111 111)⟩,⟨Z1848,(R Z5711 u96 96),Z1848,Z1848⟩,⟨(R u38 Z2767 38),(R (R Z6996 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3697,Z7717,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4748 u76 76) u120 120),Z162,Z162⟩,⟨(R u24 Z1201 24),(R Z5228 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2134,Z6095,Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R (R Z7153 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4865 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R Z5352 u96 96),Z1409,Z1409⟩,⟨Z2354,Z6738,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R Z4981 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5572 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R Z6884 u82 82),Z2541,Z2541⟩,⟨Z3533,Z7648,Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5105 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1926 38),(R Z5749 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u24 Z2872 24),(R (R Z7027 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3747,Z7744,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4773 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1289,(R Z5258 u96 96),Z1289,Z1289⟩,⟨Z2168,Z6411,Z2168,Z2168⟩,⟨(R u127 Z3151 127),(R Z7171 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,Z4903,Z475,Z475⟩,⟨(R Z1471 u21 21),Z5381,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2375,(R Z6760 u82 82),Z2375,Z2375⟩,⟨(R u63 Z3273 63),(R Z7575 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,(R (R Z5011 u76 76) u96 96),Z705,Z705⟩,⟨(R Z1760 u102 102),(R Z5606 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2596 49),(R Z6907 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3602,Z7672,Z3602,Z3602⟩⟩,⟨⟨Z970,(R Z5135 u120 120),Z970,Z970⟩,⟨(R u38 Z1942 38),(R Z5783 u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2958 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3811,Z7764,Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R (R Z7777 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z985,(R Z5142 u96 96),Z985,Z985⟩,⟨(R u38 Z1950 38),Z5788,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2978,Z7097,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),Z4780,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1294,(R (R Z5265 u96 96) u120 120),Z1294,Z1294⟩,⟨Z2179,Z6495,Z2179,Z2179⟩,⟨(R u127 Z3163 127),(R Z7218 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z492,(R (R Z4910 u76 76) u96 96),Z492,Z492⟩,⟨(R u85 Z1482 85),Z5403,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2384,(R Z6815 u116 116),Z2384,Z2384⟩,⟨(R (R Z3316 u96 96) u120 120),Z7581,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z710,(R Z5019 u76 76),Z710,Z710⟩,⟨Z1785,Z5615,Z1785,Z1785⟩,⟨(R u113 (R u83 Z2636 83) 113),(R (R Z6914 u82 82) u116 116),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3617,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R (R Z7818 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u87 (R u85 Z1065 85) 87),Z5176,(R u87 (R u85 Z1065 85) 87),(R u87 (R u85 Z1065 85) 87)⟩,⟨Z2049,Z5859,Z2049,Z2049⟩,⟨Z3012,Z7116,Z3012,Z3012⟩⟩,⟨⟨Z294,(R Z4813 u90 90),Z294,Z294⟩,⟨(R Z1362 u19 19),(R Z5304 u120 120),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨Z2231,(R Z6591 u116 116),Z2231,Z2231⟩,⟨Z3208,(R Z7237 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),(R Z4933 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,(R (R Z5518 u90 90) u120 120),Z1512,Z1512⟩,⟨(R Z2476 u44 44),Z6839,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R Z7615 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z730 15),(R Z5059 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1824,Z5670,Z1824,Z1824⟩,⟨(R u113 Z2731 113),Z6980,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3653,(R (R Z7700 u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4734 u76 76),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u65 Z118 65)⟩,⟨(R u85 Z1112 85),Z5201,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2112,Z6015,Z2112,Z2112⟩,⟨(R u127 Z3056 127),Z7137,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z392,Z4848,Z392,Z392⟩,⟨Z1398,(R (R Z5337 u90 90) u120 120),Z1398,Z1398⟩,⟨Z2339,Z6720,Z2339,Z2339⟩,⟨Z3224,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4966 u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5541 u90 90) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6866 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,Z7636,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z5078,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5716 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2797,(R (R Z7004 u44 44) u108 108),Z2797,Z2797⟩,⟨Z3706,(R (R Z7726 u44 44) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z174,(R Z4754 u90 90),Z174,Z174⟩,⟨Z1236,(R Z5234 u90 90),Z1236,Z1236⟩,⟨Z2143,Z6139,Z2143,Z2143⟩,⟨Z3110,Z7159,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),Z4887,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5366 u96 96),Z1414,Z1414⟩,⟨(R u38 Z2359 38),(R Z6745 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3253 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R (R Z4991 u76 76) u96 96),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6893,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,(R (R Z7655 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z887,(R Z5113 u90 90),Z887,Z887⟩,⟨(R u38 Z1931 38),Z5770,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2920 49),Z7032,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3761,Z7750,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u24 Z989 24),(R Z5146 u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u111 111) u119 119),(R Z5844 u120 120),(R (R (R u103 (R Z2027 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2027 u71 71) 103) u111 111) u119 119)⟩,⟨Z2987,(R (R Z7102 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u38 Z256 38),(R Z4785 u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1298,Z5273,Z1298,Z1298⟩,⟨(R Z2183 u108 108),Z6519,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3177,(R Z7223 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4916 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1496 u95 95),(R Z5409 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2393,Z6822,Z2393,Z2393⟩,⟨Z3322,Z7586,Z3322,Z3322⟩⟩,⟨⟨Z714,(R Z5040 u76 76),Z714,Z714⟩,⟨Z1789,Z5643,Z1789,Z1789⟩,⟨Z2658,Z6960,Z2658,Z2658⟩,⟨Z3632,Z7684,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R (R Z7825 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u24 Z1088 24),(R Z5180 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u103 Z2063 103),Z5865,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z3016 u90 90),(R (R Z7123 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4819 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u83 Z1369 83),Z5309,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6635 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3212,(R Z7241 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z568,(R (R Z4938 u76 76) u90 90),Z568,Z568⟩,⟨Z1516,(R Z5525 u90 90),Z1516,Z1516⟩,⟨Z2495,(R Z6845 u116 116),Z2495,Z2495⟩,⟨Z3420,(R Z7620 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z734 15),Z5063,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1831,Z5691,Z1831,Z1831⟩,⟨(R u113 (R u85 Z2744 85) 113),Z6985,(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,⟨Z3665,Z7708,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4739 u76 76),(R (R (R Z7847 u44 44) u108 108) u116 116),Z141⟩,⟨(R u24 Z1194 24),(R Z5205 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2121,(R Z6035 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z7144,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z401 u71 71),(R Z4855 u96 96),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1402,Z5342,Z1402,Z1402⟩,⟨(R Z2347 u111 111),(R (R Z6726 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3228,(R Z7272 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4972 u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5549 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z766 15),Z5084,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1879 38),(R Z5737 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7013 u116 116),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3718,(R Z7730 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z183,Z4762,Z183,Z183⟩,⟨Z1277,(R Z5247 u96 96),Z1277,Z1277⟩,⟨Z2153,Z6163,Z2153,Z2153⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7164 u44 44) u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4891 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5370 u96 96) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2363 38),(R Z6752 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3266 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R (R Z5002 u76 76) u96 96),Z694,Z694⟩,⟨(R u38 Z1724 38),(R (R Z5584 u90 90) u120 120),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2550 49),Z6897,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,Z7663,Z3578,Z3578⟩⟩,⟨⟨(R u87 (R u83 Z949 83) 87),Z5117,(R u87 (R u83 Z949 83) 87),(R u87 (R u83 Z949 83) 87)⟩,⟨(R u38 Z1935 38),Z5774,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2943 113),(R Z7041 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3765,Z7755,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,Z7799,(R u65 Z28 65)⟩,⟨(R u87 (R u85 Z1051 85) 87),Z5152,(R u87 (R u85 Z1051 85) 87),(R u87 (R u85 Z1051 85) 87)⟩,⟨(R u38 Z2041 38),(R Z5850 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2991,Z7106,Z2991,Z2991⟩⟩,⟨⟨Z268,Z4789,Z268,Z268⟩,⟨Z1302,(R Z5295 u120 120),Z1302,Z1302⟩,⟨Z2187,Z6543,Z2187,Z2187⟩,⟨Z3195,(R Z7227 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4920 u76 76),Z512,Z512⟩,⟨Z1503,Z5414,Z1503,Z1503⟩,⟨(R Z2398 u102 102),Z6828,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3327,Z7595,Z3327,Z3327⟩⟩,⟨⟨Z718,(R (R Z5048 u76 76) u120 120),Z718,Z718⟩,⟨Z1799,(R Z5657 u96 96),Z1799,Z1799⟩,⟨Z2667,(R Z6968 u116 116),Z2667,Z2667⟩,⟨Z3641,Z7689,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u76 76),(R Z7831 u116 116),(R u65 Z68 65)⟩,⟨(R u24 Z1092 24),Z5186,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2083,Z5955,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z7129,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4824 u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u83 Z1381 83),(R Z5327 u90 90),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2300,Z6667,Z2300,Z2300⟩,⟨Z3216,(R Z7246 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z587 u44 44),(R Z4942 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1520,(R Z5531 u90 90),Z1520,Z1520⟩,⟨(R (R Z2503 u108 108) u111 111),Z6849,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3437,(R (R Z7626 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),Z5069,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1840 u44 44),Z5704,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u38 Z2761 38),Z6991,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3691,Z7714,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z159,(R Z4745 u76 76),(R Z7852 u116 116),Z159⟩,⟨(R u24 Z1198 24),(R Z5223 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2130,(R (R Z6083 u44 44) u108 108),Z2130,Z2130⟩,⟨Z3080,Z7150,Z3080,Z3080⟩⟩,⟨⟨Z406,Z4861,Z406,Z406⟩,⟨Z1406,(R Z5349 u120 120),Z1406,Z1406⟩,⟨Z2351,Z6735,Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z7276 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4977 u76 76) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u24 Z1617 24),(R (R Z5569 u90 90) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2534 113),Z6880,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,Z7645,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z788 79),(R Z5102 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u103 Z1912 103),(R Z5745 u96 96),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨Z2860,Z7018,Z2860,Z2860⟩,⟨Z3735,(R Z7738 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4768,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5255 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2159 u44 44),(R Z6211 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3127 63),Z7168,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z463,(R Z4898 u120 120),Z463,Z463⟩,⟨(R Z1468 u21 21),Z5378,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2367,(R Z6757 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z7571,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z702,(R (R Z5008 u76 76) u96 96),Z702,Z702⟩,⟨Z1754,(R Z5601 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2575 113),(R Z6904 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,(R (R Z7668 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u87 (R u83 Z961 83) 87),Z5128,(R u87 (R u83 Z961 83) 87),(R u87 (R u83 Z961 83) 87)⟩,⟨(R u38 Z1939 38),(R Z5780 u120 120),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2953 113),(R Z7045 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3793,(R (R Z7761 u44 44) u108 108),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R (R (R Z7809 u44 44) u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u85 Z1058 85),Z5156,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u38 Z2045 38),Z5855,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3002,Z7112,Z3002,Z3002⟩⟩,⟨⟨Z284,Z4795,Z284,Z284⟩,⟨Z1306,Z5299,Z1306,Z1306⟩,⟨(R Z2212 u44 44),(R Z6559 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3200,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4926 u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R Z5511 u90 90),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6834 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z7604,Z3357,Z3357⟩⟩,⟨⟨Z722,(R (R Z5054 u76 76) u120 120),Z722,Z722⟩,⟨Z1818,(R Z5662 u96 96),Z1818,Z1818⟩,⟨Z2672,Z6975,Z2672,Z2672⟩,⟨Z3647,(R Z7694 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4532 u96 96),(R (R Z7835 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1096,(R Z5194 u90 90),Z1096,Z1096⟩,⟨Z2107,Z5995,Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z7133,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4835 u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1394,(R Z5333 u90 90),Z1394,Z1394⟩,⟨Z2328,(R (R Z6687 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3220,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z591 u44 44),(R Z4948 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1535,(R (R Z5537 u90 90) u96 96),Z1535,Z1535⟩,⟨(R u49 Z2510 49),Z6861,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3454,(R Z7630 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z5074 u90 90),Z758,Z758⟩,⟨Z1851,(R Z5712 u96 96),Z1851,Z1851⟩,⟨(R u38 Z2769 38),Z6997,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3699,Z7722,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z164,(R Z4749 u76 76),Z164,Z164⟩,⟨(R u24 Z1202 24),(R Z5229 u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2135,(R Z6103 u82 82),Z2135,Z2135⟩,⟨(R Z3095 u44 44),(R Z7155 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5356,Z1410,Z1410⟩,⟨Z2355,Z6739,Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z676,(R Z4984 u76 76),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z6888,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3546,(R Z7649 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5108 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),(R (R Z5750 u96 96) u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u24 Z2875 24),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3756,(R Z7745 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5261 u96 96),Z1290,Z1290⟩,⟨Z2169,(R (R Z6431 u44 44) u108 108),Z2169,Z2169⟩,⟨(R u127 Z3152 127),Z7172,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,(R Z4904 u76 76),Z478,Z478⟩,⟨(R Z1473 u21 21),Z5399,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2377,(R (R Z6761 u82 82) u116 116),Z2377,Z2377⟩,⟨(R u63 Z3274 63),Z7576,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z706,(R Z5014 u76 76),Z706,Z706⟩,⟨(R Z1761 u102 102),(R Z5607 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6909 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,(R (R Z7673 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z981 24),Z5136,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1943 38),Z5784,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,(R Z7051 u82 82),Z2961,Z2961⟩,⟨Z3813,Z7765,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R Z7779 u116 116),(R u1 Z9 1)⟩,⟨Z986,(R Z5143 u96 96),Z986,Z986⟩,⟨(R u103 Z2004 103),Z5839,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2981,Z7098,Z2981,Z2981⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R Z4781 u120 120),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1295,(R Z5266 u96 96),Z1295,Z1295⟩,⟨Z2180,Z6503,Z2180,Z2180⟩,⟨(R u127 Z3164 127),(R Z7219 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z503,(R Z4911 u76 76),Z503,Z503⟩,⟨(R u85 Z1490 85),Z5404,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2386,Z6817,Z2386,Z2386⟩,⟨Z3317,(R (R Z7583 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z711,(R Z5037 u76 76),Z711,Z711⟩,⟨(R Z1786 u39 39),Z5634,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2653,(R Z6915 u82 82),Z2653,Z2653⟩,⟨Z3618,(R (R Z7680 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,Z7821,(R u1 Z43 1)⟩,⟨(R u85 (R Z1074 u81 81) 85),Z5177,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z2050,(R Z5861 u120 120),Z2050,Z2050⟩,⟨(R Z3013 u90 90),Z7117,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4814 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1363 u19 19),Z5306,(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2235,Z6607,Z2235,Z2235⟩,⟨Z3209,(R Z7238 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4934 u76 76) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,(R Z5519 u90 90),Z1513,Z1513⟩,⟨(R Z2477 u44 44),Z6840,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,Z7616,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),Z5060,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨(R u113 Z2732 113),Z6981,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3654,Z7701,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4735 u76 76),(R (R Z7844 u44 44) u108 108),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1122,Z5202,Z1122,Z1122⟩,⟨Z2113,(R Z6019 u116 116),Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z7138,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z394,(R Z4849 u96 96),Z394,Z394⟩,⟨Z1399,(R Z5338 u90 90),Z1399,Z1399⟩,⟨(R Z2342 u111 111),Z6721,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3225,(R Z7264 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4967 u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5544 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6868,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R (R Z7638 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),Z5081,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5734 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7009,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3708,(R Z7727 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z177,(R Z4757 u96 96),Z177,Z177⟩,⟨Z1259,(R Z5236 u96 96),Z1259,Z1259⟩,⟨Z2144,Z6147,Z2144,Z2144⟩,⟨(R (R Z3118 u108 108) u116 116),Z7161,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4888,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,(R Z5367 u96 96),Z1429,Z1429⟩,⟨Z2360,Z6746,Z2360,Z2360⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127),(R Z7288 u82 82),(R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127)⟩⟩,⟨⟨Z691,(R Z4992 u76 76),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5581 u90 90) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6894,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R Z7657 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z888,(R Z5114 u90 90),Z888,Z888⟩,⟨(R u38 Z1932 38),(R Z5771 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2921 49),Z7033,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,(R Z7751 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R (R Z7789 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z994 u19 19),(R Z5147 u96 96),(R Z994 u19 19),(R Z994 u19 19)⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u111 111) u119 119),(R Z5847 u120 120),(R (R (R u103 (R Z2028 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2028 u71 71) 103) u111 111) u119 119)⟩,⟨Z2988,Z7103,Z2988,Z2988⟩⟩,⟨⟨(R u38 Z262 38),Z4786,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1299,(R Z5274 u120 120),Z1299,Z1299⟩,⟨(R Z2184 u108 108),Z6527,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3182,(R (R Z7224 u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4917 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1500,Z5411,Z1500,Z1500⟩,⟨(R Z2395 u102 102),(R (R Z6824 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3324,Z7587,Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z5042 u76 76),Z715,Z715⟩,⟨(R u103 Z1796 103),(R Z5647 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2664,Z6964,Z2664,Z2664⟩,⟨Z3633,(R Z7685 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R (R Z7826 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u24 Z1089 24),Z5182,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u103 Z2065 103),(R Z5866 u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3017 u90 90),(R Z7125 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4821 u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1371,(R Z5310 u120 120),Z1371,Z1371⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6655 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3213,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3213,Z3213⟩⟩,⟨⟨Z576,(R Z4939 u76 76),Z576,Z576⟩,⟨Z1517,(R Z5528 u90 90),Z1517,Z1517⟩,⟨Z2496,Z6846,Z2496,Z2496⟩,⟨Z3432,(R (R Z7623 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),Z5066,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,Z5692,Z1834,Z1834⟩,⟨(R u113 (R u85 Z2745 85) 113),(R (R Z6987 u44 44) u108 108),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,⟨Z3672,Z7710,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4740 u76 76) u96 96),(R (R Z7848 u44 44) u108 108),Z146⟩,⟨(R u24 Z1195 24),Z5206,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2122,Z6067,Z2122,Z2122⟩,⟨Z3068,Z7146,Z3068,Z3068⟩⟩,⟨⟨(R (R Z402 u71 71) u88 88),(R (R Z4856 u96 96) u120 120),(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,⟨Z1403,Z5345,Z1403,Z1403⟩,⟨Z2348,Z6727,Z2348,Z2348⟩,⟨Z3229,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4973 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5550 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,Z7642,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z767 15),(R Z5085 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1880 38),(R Z5738 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2804 u102 102),Z7014,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3719,Z7732,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z186,(R Z4765 u120 120),Z186,Z186⟩,⟨Z1280,Z5248,Z1280,Z1280⟩,⟨Z2154,(R Z6191 u82 82),Z2154,Z2154⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7165 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z455,Z4893,Z455,Z455⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5371 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2364,(R Z6753 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z7292 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,(R (R Z5005 u76 76) u96 96),Z695,Z695⟩,⟨Z1736,(R (R Z5585 u90 90) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2551 49),(R Z6898 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R Z7664 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u87 (R u83 Z950 83) 87),Z5120,(R u87 (R u83 Z950 83) 87),(R u87 (R u83 Z950 83) 87)⟩,⟨(R u38 Z1936 38),Z5775,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),(R Z7042 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3771,Z7758,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3863,(R Z7800 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u87 (R u85 Z1052 85) 87),Z5153,(R u87 (R u85 Z1052 85) 87),(R u87 (R u85 Z1052 85) 87)⟩,⟨(R u38 Z2042 38),(R Z5851 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2992,Z7107,Z2992,Z2992⟩⟩,⟨⟨Z275,Z4792,Z275,Z275⟩,⟨Z1303,Z5296,Z1303,Z1303⟩,⟨(R Z2188 u108 108),(R (R Z6549 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3197,(R Z7228 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4921 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5415 u120 120),Z1504,Z1504⟩,⟨(R Z2399 u102 102),Z6829,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3328,Z7596,Z3328,Z3328⟩⟩,⟨⟨Z719,(R Z5049 u76 76),Z719,Z719⟩,⟨(R u103 Z1808 103),(R Z5659 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2669,Z6971,Z2669,Z2669⟩,⟨Z3642,Z7690,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4377 u90 90) u96 96),Z7832,(R u65 Z70 65)⟩,⟨Z1093,(R Z5187 u120 120),Z1093,Z1093⟩,⟨Z2084,Z5959,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7130,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4825 u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u83 Z1382 83),(R Z5328 u90 90),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2318,(R (R Z6675 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3217,(R Z7247 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z588 u44 44),(R Z4945 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1525,(R (R Z5532 u90 90) u96 96),Z1525,Z1525⟩,⟨(R Z2504 u111 111),(R (R Z6851 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3439,(R Z7627 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z743 79),(R Z5070 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1843 u44 44),(R Z5706 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2762,Z6993,Z2762,Z2762⟩,⟨Z3694,(R Z7715 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z160,(R Z4746 u76 76),Z160,Z160⟩,⟨(R u24 Z1199 24),(R (R Z5224 u90 90) u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2131,Z6087,Z2131,Z2131⟩,⟨Z3086,Z7151,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),Z4863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5350,Z1407,Z1407⟩,⟨Z2352,Z6736,Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7277 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4978 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z5570 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2537 113),(R Z6881 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3515,Z7646,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z793 79),(R Z5103 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),(R (R Z5747 u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2866 24),(R Z7019 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3739,Z7741,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z4770 u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5256,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2162 u44 44),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3128 63),Z7169,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z471,(R Z4901 u120 120),Z471,Z471⟩,⟨(R Z1469 u21 21),(R Z5379 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u38 Z2368 38),(R Z6758 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3271 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z703,(R (R (R Z5009 u76 76) u96 96) u120 120),Z703,Z703⟩,⟨Z1758,(R Z5603 u96 96),Z1758,Z1758⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6905 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3595,(R Z7670 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u83 Z963 83),Z5131,(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R u38 Z1940 38),Z5781,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2955 113),(R Z7046 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3794,(R (R Z7762 u44 44) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R (R Z7810 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u85 Z1059 85),Z5173,(R u85 Z1059 85),(R u85 Z1059 85)⟩,⟨(R u38 Z2046 38),Z5856,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3003,(R (R Z7113 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z285,(R Z4796 u120 120),Z285,Z285⟩,⟨Z1307,(R Z5300 u120 120),Z1307,Z1307⟩,⟨(R Z2214 u44 44),Z6563,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,(R Z7234 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4927 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,(R Z5514 u90 90),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6835,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R (R Z7607 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z723,(R (R Z5055 u76 76) u120 120),Z723,Z723⟩,⟨Z1819,Z5665,Z1819,Z1819⟩,⟨Z2673,(R (R Z6977 u44 44) u108 108),Z2673,Z2673⟩,⟨Z3649,Z7695,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4679,(R (R Z7836 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z1101 u21 21),Z5195,(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z2108,Z6007,Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z7134 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4838 u96 96),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1395,(R Z5334 u90 90),Z1395,Z1395⟩,⟨Z2329,Z6695,Z2329,Z2329⟩,⟨Z3221,(R (R Z7254 u82 82) u116 116),Z3221,Z3221⟩⟩,⟨⟨Z618,(R (R Z4949 u76 76) u120 120),Z618,Z618⟩,⟨Z1536,(R (R Z5538 u90 90) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6862,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,(R Z7631 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),Z5075,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1857,(R Z5713 u96 96),Z1857,Z1857⟩,⟨(R u38 Z2773 38),(R Z6998 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3701,(R (R Z7723 u44 44) u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z166,(R Z4750 u76 76),Z166,Z166⟩,⟨(R u24 (R Z1203 u23 23) 24),(R Z5231 u90 90),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨Z2136,Z6123,Z2136,Z2136⟩,⟨(R Z3096 u44 44),Z7156,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4867,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,(R Z5360 u120 120),Z1411,Z1411⟩,⟨(R u38 Z2356 38),Z6740,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,(R Z4986 u76 76),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5574 u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6890,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,Z7650,Z3547,Z3547⟩⟩,⟨⟨Z875,(R Z5109 u90 90),Z875,Z875⟩,⟨(R u38 Z1928 38),(R (R Z5751 u96 96) u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u24 Z2877 24),(R (R Z7029 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3758,Z7746,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4777,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1291,(R Z5262 u96 96),Z1291,Z1291⟩,⟨Z2170,Z6455,Z2170,Z2170⟩,⟨(R u127 Z3153 127),(R Z7215 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z480,(R Z4905 u76 76),Z480,Z480⟩,⟨(R u85 Z1478 85),(R Z5400 u120 120),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2378,(R Z6762 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3291 127),Z7577,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z707,(R Z5016 u76 76),Z707,Z707⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u49 Z2608 49),(R Z6910 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3614,Z7674,Z3614,Z3614⟩⟩,⟨⟨(R u24 Z982 24),Z5137,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1944 38),Z5785,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2965,(R Z7052 u82 82),Z2965,Z2965⟩,⟨Z3823,(R Z7766 u116 116),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36112 ok36112)
