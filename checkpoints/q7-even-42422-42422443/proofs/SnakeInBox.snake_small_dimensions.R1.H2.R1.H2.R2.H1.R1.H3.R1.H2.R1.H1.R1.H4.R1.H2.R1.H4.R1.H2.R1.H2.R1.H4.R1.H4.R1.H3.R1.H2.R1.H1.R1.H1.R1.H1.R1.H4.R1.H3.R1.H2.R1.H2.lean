import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s23140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420223621556246741008) (lf 57349) (lf 57349)) (node (lf 89464347826477860678565896) (lf 123151745384506) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1728595) (lf 8117477200926966628372) (lf 1728595) (lf 1728595)) (lf 136905775554793)) (node (node (lf 900812294115631238) (lf 963862685005709336) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3825623077) (lf 122607492284452) (lf 3825623077) (lf 3825623077)) (node (lf 1810525) (lf 1098987168514752548) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 7674566190327676371080) (lf 981880382318559260) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 97926090784102505085681668) (lf 9002812823478508863496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 882803388063301680) (lf 15638241477) (lf 15638241477)) (lf 3342675)) (node (node (lf 221199) (lf 1008898681950797864) (lf 221199) (lf 221199)) (node (lf 59928820162635) (lf 7674674273965792755724) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943823) (lf 108864805060676) (lf 16040943823) (lf 16040943823)) (lf 4496523288))) (node (node (node (lf 7158066364012550996100) (lf 7379517363785671557136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 8265096218100487585864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 91262686642212) (lf 51132995625029) (lf 51132995625029)) (lf 16846315739)) (node (node (lf 1946296333) (lf 100060658843672) (lf 1946296333) (lf 1946296333)) (node (lf 93696104730989123407855654) (lf 15570108479) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 765703199339659302) (lf 794719) (lf 794719)) (lf 3457321)) (node (node (lf 5704425491) (lf 117653516156956) (lf 5704425491) (lf 5704425491)) (node (lf 113812943986823) (lf 6272559594774731063308) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 936856480001851440) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 2214797329) (lf 1008898683024703528) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468941) (lf 8560226075896518934540) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991998988336) (lf 8707908145663846449220) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 5100822556))) (node (node (node (lf 13221601413) (lf 954842291477512208) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 981902372551442508) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 97859890708516) (lf 134705007206549) (lf 134705007206549)) (lf 974959)) (node (node (lf 5301985295) (lf 119852807847960) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 81372987424776) (lf 3825655849) (lf 3825655849)) (node (lf 1013431976714698912) (lf 127554489745446) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424567)) (node (node (lf 14429642899) (lf 1117012562409111580) (lf 14429642899) (lf 14429642899)) (node (lf 57729259970569) (lf 1044912086343516172) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 1098992666072973360) (lf 128108474212521) (lf 128108474212521)) (lf 3473785)) (node (node (lf 88859811120682653817520134) (lf 9150485876150976970798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1044916484390027284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 120960238452816) (lf 2007157) (lf 2007157)) (lf 1008906383028650038))) (node (node (node (lf 22541666230281) (lf 95660598853656) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 1117005965339525198) (lf 3288719377) (lf 3288719377)) (node (lf 999917328870719638) (lf 936849882931986468) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 44533509398541) (lf 783718697226534940) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909018) (lf 8560036922513145774088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 8707691958588081111082) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 14698111123) (lf 819747498674798632) (lf 14698111123) (lf 14698111123)) (node (lf 1044949476249747592) (lf 8707628891700623392780) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 8707773027779420438578) (lf 16040943819) (lf 16040943819)) (lf 819744752043212816)) (node (node (lf 26940786663433) (lf 9150485880549023481910) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395921) (lf 1044916484390125588) (lf 53331750395921) (lf 53331750395921)) (lf 16712130775) (lf 819734300642705424)))) (node (node (node (node (lf 1138821) (lf 7600815242275805528080) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 123152819290170) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953392339) (lf 8707800032884510294036) (lf 120410953392339) (lf 120410953392339)) (lf 136905708437736)) (node (node (lf 5033271307) (lf 1116985074618007576) (lf 5033271307) (lf 5033271307)) (node (lf 7852154917) (lf 14966669354) (lf 7852154917) (lf 7852154917)) (node (lf 51133398294605) (lf 1044949469739221028) (lf 51133398294605) (lf 51133398294605)) (lf 3440925)) (node (node (lf 5570207763) (lf 100060658843676) (lf 5570207763) (lf 5570207763)) (node (lf 1026937276696404162) (lf 7674728314962298044424) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1099008067021611204) (lf 1062947375842476080) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3490135)) (node (node (lf 1319063) (lf 8265069178910537269288) (lf 1319063) (lf 1319063)) (node (lf 42336231399437) (lf 7674728317161321299980) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 8117477227315245695044) (lf 16040714415) (lf 16040714415)) (lf 10939219992))) (node (node (node (lf 2483101701) (lf 819734304535265296) (lf 2483101701) (lf 2483101701)) (node (lf 2885984269) (lf 9150593976835685220424) (lf 2885984269) (lf 2885984269)) (node (lf 64327135158293) (lf 1044926379994693668) (lf 64327135158293) (lf 64327135158293)) (lf 2056429)) (node (node (lf 81000833945388945089052676) (lf 109955995090968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 1099000919389798492) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 882796790993518630) (lf 1843423) (lf 1843423)) (lf 3522861)) (node (node (lf 1946329093) (lf 136347495530524) (lf 1946329093) (lf 1946329093)) (node (lf 8486430125394151096454) (lf 8559955859918876213260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 1062957271447273520) (lf 66528037642313) (lf 66528037642313)) (lf 3309929)) (node (node (lf 15100813457) (lf 819750794793762862) (lf 15100813457) (lf 15100813457)) (node (lf 100948774286038799349235726) (lf 129751768203276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986896979) (lf 114362497499206) (lf 7986896979) (lf 7986896979)) (lf 92369915953192))) (node (node (node (lf 4765048839) (lf 7822347307946563190800) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 1008926169741606988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269653364884) (lf 114354578391076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056431)) (node (node (lf 13892722831) (lf 954876376337989656) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 74770012209160) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 882798990016774186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 783718698031890472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 110514274869385) (lf 8560036924712169029644) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 15838576688) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3416479)) (node (node (lf 100616656707719) (lf 1116988373153185838) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434573) (lf 765693303735009300) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662549) (lf 127557442535506) (lf 16443662549) (lf 16443662549)) (lf 10939662394))) (node (node (node (lf 79791760605864921497911300) (lf 116553869918232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688721) (lf 1117009263874408532) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278219) (lf 891820483057057828) (lf 51133398278219) (lf 51133398278219)) (lf 3326217)) (node (node (lf 82209907429028706310520840) (lf 927833887449874460) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 516143) (lf 7674611221371986198536) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 9002893906963499352106) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 51129237020685) (lf 1008898681950650408) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 882782497342357516) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 127555295051826) (lf 15772246187) (lf 15772246187)) (lf 927831143100301328)) (node (node (lf 57727112241161) (lf 981884780365316150) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843385361) (lf 7305712375291212873748) (lf 62127843385361) (lf 62127843385361)) (lf 16577781943) (lf 954842291477086224)))) (node (node (node (node (lf 1138823) (lf 6715398548333900709904) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 1008916274136842312) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410819158163) (lf 120956211920916) (lf 120410819158163) (lf 120410819158163)) (lf 136905574121656)) (node (node (lf 11476770955) (lf 95662612267032) (lf 11476770955) (lf 11476770955)) (node (lf 7852204053) (lf 14966882372) (lf 7852204053) (lf 7852204053)) (node (lf 53332555767837) (lf 14764703780) (lf 53332555767837) (lf 53332555767837)) (lf 3359007)) (node (node (lf 12013707411) (lf 7516667932) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 909828284765110320) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 1269903) (lf 954855487496159272) (lf 1269903) (lf 1269903)) (node (lf 51132727140421) (lf 8707754992490189996044) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722695761) (lf 8560226106682844512324) (lf 62129722695761) (lf 62129722695761)) (lf 116559171977240))) (node (node (node (lf 4630618117) (lf 79172353867792) (lf 4630618117) (lf 4630618117)) (node (lf 7315267621) (lf 1008919572671742028) (lf 7315267621) (lf 7315267621)) (node (lf 64327135043605) (lf 882798990016725028) (lf 64327135043605) (lf 64327135043605)) (lf 2007261)) (node (node (lf 9664831626) (lf 136347495383064) (lf 9664831626) (lf 9664831626)) (node (lf 135802102669463) (lf 630578717843881992) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 1044926379994775590) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 14228299922) (lf 1008922871206674460) (lf 14228299922) (lf 14228299922)) (node (lf 44535120453701) (lf 76969035464716) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 936859778536783920) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457393)) (node (node (lf 1368227) (lf 9150404811357684154414) (lf 1368227) (lf 1368227)) (node (lf 131405666967755) (lf 9003074034455920082956) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 129755660517446) (lf 16846332147) (lf 16846332147)) (lf 92369916395560))) (node (node (node (lf 13355786375) (lf 8265096187314162008080) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 1117015860944044108) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 129749620228132) (lf 1761367) (lf 1761367)) (lf 137455464202462)) (node (node (lf 13892706439) (lf 981901273039798296) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 891787497707962376) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 990885382684278826) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 10330428900450345598996) (lf 8264925063722461151272) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 128107132035269) (lf 6789167508031340363788) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1062977062656868400) (lf 1925227) (lf 1925227)) (lf 3539327)) (node (node (lf 8486322021408760414342) (lf 954858786031042606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523123217) (lf 8707628896098669903892) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443547861) (lf 129757136912476) (lf 16443547861) (lf 16443547861)) (lf 113260637323342))) (node (node (node (lf 110510650499207) (lf 136347495137304) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695639569) (lf 1117015860944175200) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139091) (lf 990899676335603748) (lf 138003542139091) (lf 138003542139091)) (lf 3440913)) (node (node (lf 79724190736521) (lf 1008898681950502940) (lf 79724190736521) (lf 79724190736521)) (node (lf 581699) (lf 801715503818473480) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 114360618450986) (lf 7852630117) (lf 7852630117)) (lf 3359055)) (node (node (lf 10478164982626875817996) (lf 7822320299542938452008) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129206509461643) (lf 9395634188) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194637) (lf 8707908135768241799218) (lf 7584194637) (lf 7584194637)) (lf 981891930814890000)) (node (node (lf 31338833158153) (lf 8265069186607118663734) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085573265) (lf 101165002326036) (lf 123709085573265) (lf 123709085573265)) (lf 66528440393833) (lf 756683904920027152)))) (node (node (node (node (lf 1335435) (lf 7822203192758487072784) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 8265069196502723313736) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929188018558074372242) (lf 8707854076080038838292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8255135803)) (node (node (lf 11476885643) (lf 95665028186136) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460663029780) (lf 14966997074) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14832853205) (lf 1062970465587003428) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 12013756563) (lf 109958679560220) (lf 12013756563) (lf 12013756563)) (node (lf 98531217785703672605851654) (lf 127552476479496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1044936275599491120) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 1318945) (lf 9150548923247225389096) (lf 1318945) (lf 1318945)) (node (lf 59928820162573) (lf 8707773006888699510796) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 129755526299716) (lf 62129454063665) (lf 62129454063665)) (lf 92369915805724))) (node (node (node (lf 9463472261) (lf 8265042144118633463824) (lf 9463472261) (lf 9463472261)) (node (lf 1351139265060618276) (lf 981901273039798348) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 134704470319301) (lf 990885382684229668) (lf 134704470319301) (lf 134704470319301)) (lf 1056887)) (node (node (lf 3154255887) (lf 1117002666804314136) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277846) (lf 9002641686692668473352) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 106390194929471084095471648) (lf 8560118003799113007142) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3391797)) (node (node (lf 3691192343) (lf 1008923970718318620) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453641) (lf 891789696731217932) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915945) (lf 13959299120) (lf 136904835915945) (lf 136904835915945)) (lf 3375481)) (node (node (lf 303109) (lf 1116988373153038382) (lf 303109) (lf 303109)) (node (lf 8781650092566125297862) (lf 882786895388770324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 120959835799626) (lf 16577880243) (lf 16577880243)) (lf 95668451278894))) (node (node (node (lf 13355901063) (lf 1008885488885170192) (lf 13355901063) (lf 13355901063)) (node (lf 130853629149326) (lf 8043744299713359953998) (lf 130853629149326) (lf 130853629149326)) (node (lf 118211661586583) (lf 891810587452260388) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 26939175854089) (lf 119854284357656) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622825) (lf 1062924286098178056) (lf 16711622825) (lf 16711622825)) (node (lf 1892547) (lf 8117369126630537445418) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 1269787) (lf 7379517376979811090472) (lf 1269787) (lf 1269787)) (node (lf 1044949476249747652) (lf 7674611223571009454092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 8707746006181656166450) (lf 16040960235) (lf 16040960235)) (lf 107212047613968)) (node (node (lf 31338833174565) (lf 900819986133090358) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750395977) (lf 882786895388868628) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 9003056064037875679324) (lf 8121147447) (lf 8121147447)) (lf 136350381572208))) (node (node (node (lf 110512261177481) (lf 900812289282998296) (lf 110512261177481) (lf 110512261177481)) (node (lf 100067571941522) (lf 1099000913752653832) (lf 100067571941522) (lf 100067571941522)) (node (lf 8191345281055680184474) (lf 936857579513495588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385)) (node (node (lf 114908697043081) (lf 95661404307484) (lf 114908697043081) (lf 114908697043081)) (node (lf 1630403) (lf 1044909887320358920) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 129753781469226) (lf 7852564517) (lf 7852564517)) (lf 3162451)) (node (node (lf 270359) (lf 927833887450169384) (lf 270359) (lf 270359)) (node (lf 1053962173196812426) (lf 1098955282677366796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 8707800052675719594040) (lf 7584211047) (lf 7584211047)) (lf 107212048302096)) (node (node (lf 57728186064937) (lf 1116992771199991862) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912791167120) (lf 8117450179329202356244) (lf 114912791167120) (lf 114912791167120)) (lf 13872528070710259515448) (lf 954842291477118992))))) (node (node (node (node (node (lf 286725) (lf 6715371526736136437776) (lf 286725) (lf 286725)) (node (lf 101716168335497) (lf 7516815418) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618231379) (lf 8707773011286746021908) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554745)) (node (node (lf 900812294115631236) (lf 981877083783626776) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825623061) (lf 1826852) (lf 3825623061) (lf 3825623061)) (node (lf 53332555817045) (lf 990902974870536228) (lf 53332555817045) (lf 53332555817045)) (lf 3522841)) (node (node (lf 936836693155233932) (lf 1008901980485435420) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 97926681079912863791333380) (lf 101164197019656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 936846584397054000) (lf 16443613413) (lf 16443613413)) (lf 3490133)) (node (node (lf 188431) (lf 92366493548584) (lf 188431) (lf 188431)) (node (lf 44535388921869) (lf 101164465455116) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 8560181070686570725444) (lf 16040943791) (lf 16040943791)) (lf 92369915805720))) (node (node (node (lf 1089541) (lf 819734302119346192) (lf 1089541) (lf 1089541)) (node (lf 3288686629) (lf 954873079682203720) (lf 3288686629) (lf 3288686629)) (node (lf 51132995624981) (lf 828753594659684388) (lf 51132995624981) (lf 51132995624981)) (lf 16846250203)) (node (node (lf 42333143965709) (lf 954863182198259736) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 15571083368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 8707628905994274553894) (lf 778331) (lf 778331)) (lf 3440941)) (node (node (lf 1946361877) (lf 119852807847964) (lf 1946361877) (lf 1946361877)) (node (lf 127008023060679) (lf 666609713886167052) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 13153894448) (lf 1908841) (lf 1908841)) (lf 3309923)) (node (node (lf 6509830169) (lf 9150593959243499175976) (lf 6509830169) (lf 6509830169)) (node (lf 100344827885064449117683724) (lf 8707800028486463782924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 111225898279995991730552880) (lf 9003074065242245660740) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 13086851100))) (node (node (node (lf 13221666949) (lf 1008885487811264528) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 1008923970718318668) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 101158828245028) (lf 134704470204565) (lf 134704470204565)) (lf 974943)) (node (node (lf 9731956875) (lf 123151745384472) (lf 9731956875) (lf 9731956875)) (node (lf 3825655833) (lf 9002677715489687502856) (lf 3825655833) (lf 3825655833)) (node (lf 123709957996704) (lf 129753513033766) (lf 123709957996704) (lf 123709957996704)) (lf 3473719)) (node (node (lf 12282159239) (lf 123152819290140) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 1062926485121433612) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1098993765584617520) (lf 136904835670185) (lf 136904835670185)) (lf 3506553)) (node (node (lf 100617059377319) (lf 954858784151928878) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 1062930883167944724) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 127557308317776) (lf 8121131093) (lf 8121131093)) (lf 100066497790006))) (node (node (node (lf 40133852274697) (lf 100059182235672) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 963886876006727764) (lf 7583703087) (lf 7583703087)) (node (lf 1108007568553951382) (lf 12348489764) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 44533509398537) (lf 819747494782369820) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 8707610875103090622472) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 7674728333653995716650) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 14698111115) (lf 9150404808059149271080) (lf 14698111115) (lf 14698111115)) (node (lf 1044949476249731208) (lf 9002776796880513089548) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 8707800049377184710706) (lf 16040943787) (lf 16040943787)) (lf 878301992559493136)) (node (node (lf 57727649128487) (lf 927841584031563830) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843418129) (lf 1062930883168043028) (lf 62127843418129) (lf 62127843418129)) (lf 16712130743) (lf 79168729710608)))) (node (node (node (node (lf 1204357) (lf 8264898028930557345808) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 136347495825466) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 9002947938064399990804) (lf 133605092925651) (lf 133605092925651)) (lf 1121531563521933496)) (node (node (lf 5033517067) (lf 819750793317302296) (lf 5033517067) (lf 5033517067)) (node (lf 7852154901) (lf 778288) (lf 7852154901) (lf 7852154901)) (node (lf 51133398294557) (lf 1062963868517138468) (lf 51133398294557) (lf 51133398294557)) (lf 3473693)) (node (node (lf 5570453523) (lf 954863182198259740) (lf 5570453523) (lf 5570453523)) (node (lf 954873085387358340) (lf 107761266884616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274567) (lf 1098976173398310960) (lf 7047274567) (lf 7047274567)) (lf 3539287)) (node (node (lf 1319055) (lf 927833889731887144) (lf 1319055) (lf 1319055)) (node (lf 59929625469003) (lf 107761535320076) (lf 59929625469003) (lf 59929625469003)) (node (lf 1076488969238724782) (lf 8707773037675025088580) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 10939367448))) (node (node (node (lf 4630585349) (lf 9150404794865009737744) (lf 4630585349) (lf 4630585349)) (node (lf 7315218469) (lf 1117002666804641864) (lf 7315218469) (lf 7315218469)) (node (lf 64327672045637) (lf 1062940778772611108) (lf 64327672045637) (lf 64327672045637)) (lf 2056413)) (node (node (lf 79174300680324) (lf 5100748824) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669491) (lf 5460866824533992112136) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 891803990382477350) (lf 1827035) (lf 1827035)) (lf 3359023)) (node (node (lf 5704491029) (lf 1008919572671741980) (lf 5704491029) (lf 5704491029)) (node (lf 8486466154191170060422) (lf 8707529812508821061644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 1098986069003108400) (lf 66528037642281) (lf 66528037642281)) (lf 3342697)) (node (node (lf 1843361) (lf 7822239238048180518958) (lf 1843361) (lf 1843361)) (node (lf 100949364644900102929465358) (lf 8707854071681992327180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 8117504250012521594950) (lf 8255332435) (lf 8255332435)) (lf 107213658619944))) (node (node (node (lf 9597689991) (lf 8265069165716397735952) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 119854284357708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098995421161226388) (lf 393252) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056415)) (node (node (lf 11745222795) (lf 1008919572671741976) (lf 11745222795) (lf 11745222795)) (node (lf 3825541145) (lf 801715503818375176) (lf 3825541145) (lf 3825541145)) (node (lf 1892581) (lf 891806189405732906) (lf 1892581) (lf 1892581)) (lf 3391803)) (node (node (lf 31337759285257) (lf 7379481348182792060968) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107132035271) (lf 8707610877302113878028) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 16375513136) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3383707)) (node (node (lf 6715398561535624495238) (lf 7822347324439237607470) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523155985) (lf 6567806583544469602324) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114405) (lf 134154512400466) (lf 16712114405) (lf 16712114405)) (lf 136350381572154))) (node (node (node (lf 79791760605869319544422404) (lf 119852807454744) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 8265123247394833252438) (lf 3288670225) (lf 3288670225)) (node (lf 67626206978131) (lf 909834881834975268) (lf 67626206978131) (lf 67626206978131)) (lf 3326221)) (node (node (lf 82209907429036952849072140) (lf 954855485616750620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515681) (lf 93467615510536) (lf 1515681) (lf 1515681)) (node (lf 7852597349) (lf 7674737340853250474026) (lf 7852597349) (lf 7852597349)) (lf 3162443)) (node (node (lf 10477894764999764770828) (lf 92366493401128) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 58829174300683) (lf 891789696731316236) (lf 58829174300683) (lf 58829174300683)) (node (lf 9224444023324234301610) (lf 129754318340146) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 927848735286345744)) (node (node (lf 31339370061861) (lf 1008906378532192310) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 7674647256766074994708) (lf 62128917192721) (lf 62128917192721)) (lf 16577650871) (lf 1008885487810838544)))) (node (node (node (node (lf 1204359) (lf 783705503892357136) (lf 1204359) (lf 1204359)) (node (lf 127555698237576) (lf 109958679593032) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605092909203) (lf 127553281785876) (lf 133605092909203) (lf 133605092909203)) (lf 2056315)) (node (node (lf 13624254603) (lf 954858784151683096) (lf 13624254603) (lf 13624254603)) (node (lf 7852040213) (lf 14966898758) (lf 7852040213) (lf 7852040213)) (node (lf 53332555702301) (lf 15570108452) (lf 53332555702301) (lf 53332555702301)) (lf 3408159)) (node (node (lf 14161191059) (lf 109956263641116) (lf 14161191059) (lf 14161191059)) (node (lf 47834058006599) (lf 8560181037701221892104) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 936849882931986480) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 1237135) (lf 9150539916047970631720) (lf 1237135) (lf 1237135)) (node (lf 59928820162629) (lf 7674755338759085572108) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695729) (lf 115461874925636) (lf 62129722695729) (lf 62129722695729)) (lf 116561319460888))) (node (node (node (lf 2483200005) (lf 900799095412162576) (lf 2483200005) (lf 2483200005)) (node (lf 7315267597) (lf 113257214492748) (lf 7315267597) (lf 7315267597)) (node (lf 12544308438262509879364) (lf 891806189405683748) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1941725)) (node (node (lf 9463480452) (lf 109956263641112) (lf 9463480452) (lf 9463480452)) (node (lf 135801968418983) (lf 6567671468958578475016) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695248) (lf 1062940778772693030) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3309873)) (node (node (lf 116558232961156) (lf 116555749425180) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259987013) (lf 801717702841630732) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 13556596784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3482023)) (node (node (lf 1400995) (lf 954858784151781422) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 765693303332306964) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 9003074066341757288518) (lf 16443662547) (lf 16443662547)) (lf 819750800632234030))) (node (node (node (lf 11208351879) (lf 954842293356625936) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 136347495825484) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 134148203610148) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034801)) (node (node (lf 13892968591) (lf 1008922871206674456) (lf 13892968591) (lf 13892968591)) (node (lf 12416639145) (lf 936823494652755976) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 1044928579018031146) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 10330428896601853558792) (lf 783718701655769128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 114912455598217) (lf 7231889365801174908940) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 1099005860212703280) (lf 7315742795) (lf 7315742795)) (lf 89619861536784)) (node (node (lf 8486322024707295297670) (lf 1008901981559586862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 9002776801278559600660) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117027414004498644) (lf 129757942218856) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1117005968225271886))) (node (node (node (lf 92918464454789) (lf 783718697226534936) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124826914795094032) (lf 1826879) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733439131) (lf 1044942872669356068) (lf 121510733439131) (lf 121510733439131)) (lf 3457297)) (node (node (lf 114908697059469) (lf 92366493253660) (lf 114908697059469) (lf 114908697059469)) (node (lf 614467) (lf 828737101985349640) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8560226092389193351210) (lf 7315693637) (lf 7315693637)) (lf 3408207)) (node (node (lf 10478164980977407000588) (lf 8265042157312772997160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1053962173398212802) (lf 990868890009862156) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906717924) (lf 9003056040948131495986) (lf 15906717924) (lf 15906717924)) (lf 1008895936393117712)) (node (node (lf 57728185999397) (lf 954863184077553718) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709085524113) (lf 8707691946493453205524) (lf 123709085524113) (lf 123709085524113)) (lf 66528306077753) (lf 783705503086903312)))) (node (node (node (node (lf 1597579) (lf 8264925050528321617936) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 927851481917931592) (lf 95668988559498) (lf 95668988559498)) (node (lf 8929206032956583854226) (lf 8707908119275567382548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2056435)) (node (node (lf 13624369291) (lf 1116988373152940056) (lf 13624369291) (lf 13624369291)) (node (lf 1387172460662915092) (lf 1004423677276291154) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 15101305045) (lf 1062977062656868388) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 14161240211) (lf 1117002666804314140) (lf 14161240211) (lf 14161240211)) (node (lf 98531217821732469624815622) (lf 129751499767816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1062950674377408560) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 2214830105) (lf 8265123222106065813544) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 7748569336651822268428) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991999184976) (lf 134153572876356) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 95668450738204))) (node (node (node (lf 10000343173) (lf 900799097828081680) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265060618252) (lf 1008922871206674508) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 134704470319253) (lf 1044928579017981988) (lf 134704470319253) (lf 134704470319253)) (lf 1056879)) (node (node (lf 5301739535) (lf 113254932774936) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685179542) (lf 666607514057605128) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12987084341976450596896) (lf 8560172046994641551398) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3424565)) (node (node (lf 5838675991) (lf 117655261069340) (lf 5838675991) (lf 5838675991)) (node (lf 57729259986953) (lf 936825693676011532) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 990906273405468720) (lf 128108608430249) (lf 128108608430249)) (lf 3408249)) (node (node (lf 1368103) (lf 7822320302841473335342) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 891794094777729044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 127556905664586) (lf 16846315731) (lf 16846315731)) (lf 1116988376039227438))) (node (node (node (lf 13356032135) (lf 9150593946049359642640) (lf 13356032135) (lf 13356032135)) (node (lf 130853629116558) (lf 8265105228598277226574) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164759) (lf 936846584397053988) (lf 135804116164759) (lf 135804116164759)) (lf 3187075)) (node (node (lf 44531361898505) (lf 123152819290136) (lf 44531361898505) (lf 44531361898505)) (node (lf 136351858475176) (lf 1098953083654012936) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892515) (lf 8707664936990316838954) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 3959660571) (lf 819747496258879528) (lf 3959660571) (lf 3959660571)) (node (lf 936859236700815496) (lf 93467883945996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846266603) (lf 9002893911361545863218) (lf 16846266603) (lf 16846266603)) (lf 756694357259911184)) (node (node (lf 22542605918217) (lf 7600959378354602573878) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 936830091722620948) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 9003074078436385194076) (lf 7986667575) (lf 7986667575)) (lf 79166716444688))) (node (node (node (lf 756683911430455428) (lf 92364077334552) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133053122240674) (lf 14966423564) (lf 133053122240674) (lf 133053122240674)) (node (lf 9224371956933029675162) (lf 13288128548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408153)) (node (node (lf 114909770817677) (lf 95662612267036) (lf 114909770817677) (lf 114909770817677)) (node (lf 1663171) (lf 1062924286098276360) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8707908131370195288106) (lf 6778560549) (lf 6778560549)) (lf 3195219)) (node (node (lf 270351) (lf 954855485617045544) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 8117369110137863028748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 129754720993336) (lf 7584211023) (lf 7584211023)) (lf 1116982327450206224)) (node (node (lf 57727649128457) (lf 109956263641146) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329751184) (lf 8707745989688981749780) (lf 123159329751184) (lf 123159329751184)) (lf 13872496543863466164280) (lf 1008885487810871312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379454313390888255504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 136347495530554) (lf 128105521160359) (lf 128105521160359)) (node (lf 63227757764691) (lf 114359142055956) (lf 63227757764691) (lf 63227757764691)) (lf 136905775456441)) (node (node (lf 1138699) (lf 1008898681950502936) (lf 1138699) (lf 1138699)) (node (lf 7852204083) (lf 134155384815652) (lf 7852204083) (lf 7852204083)) (node (lf 53332555817037) (lf 1062960569982205988) (lf 53332555817037) (lf 53332555817037)) (lf 3375389)) (node (node (lf 936836693155233928) (lf 95665028186140) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 97926681115941660810297348) (lf 8560117987306438590472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 11945787440) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 86441664369572614215221262) (lf 1116985074618302504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 8707691942095406694412) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 7674755369545411149892) (lf 16040911055) (lf 16040911055)) (lf 95668450738200))) (node (node (node (lf 872488965) (lf 7600878292670588829712) (lf 872488965) (lf 872488965)) (node (lf 3288686605) (lf 9150539933640156676168) (lf 3288686605) (lf 3288686605)) (node (lf 64327135158341) (lf 882796790993436708) (lf 64327135158341) (lf 64327135158341)) (lf 16846332141)) (node (node (lf 5167521805) (lf 100063074762776) (lf 5167521805) (lf 5167521805)) (node (lf 93696104730989123407757334) (lf 15839518828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 801731996492890150) (lf 778327) (lf 778327)) (lf 3457325)) (node (node (lf 46731190542357) (lf 123151745384476) (lf 46731190542357) (lf 46731190542357)) (node (lf 8486466157489772093634) (lf 6789068428839538032652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 990899676335603760) (lf 66528037642343) (lf 66528037642343)) (lf 3178857)) (node (node (lf 6509830161) (lf 1116985074618597416) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 120955675049996) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 7674755370644922777670) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 783718705078321192))) (node (node (node (lf 2617319431) (lf 79172354015248) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 117655261069388) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364932) (lf 107756703318052) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 115457138689183988937637950)) (node (node (lf 9731956871) (lf 7516815384) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 747672307484622856) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 8707908129171172032550) (lf 942181) (lf 942181)) (lf 3506487)) (node (node (lf 14429642887) (lf 1117015860944044060) (lf 14429642887) (lf 14429642887)) (node (lf 114912455614661) (lf 1098955282677268492) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 14764703792) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3187075)) (node (node (lf 96218610196615) (lf 1008901980485681198) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523156041) (lf 1098959680723779604) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114419) (lf 129756331606096) (lf 16712114419) (lf 16712114419)) (lf 1116992774085738550))) (node (node (node (lf 40134926016521) (lf 3892543512) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189333009) (lf 8265123246295321624660) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553853078) (lf 1044936275599491108) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211529)) (node (node (lf 82208726765350394861289480) (lf 900812289282998300) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 516155) (lf 765686706665242632) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 8560172049193664806954) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591)) (node (node (lf 119857170497674) (lf 92364077482024) (lf 119857170497674) (lf 119857170497674)) (node (lf 1663051) (lf 801717702841729036) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 9002947954557074407474) (lf 16846250187) (lf 16846250187)) (lf 89619861815312)) (node (node (lf 31338833174537) (lf 954863182198439990) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192777) (lf 1098959680723877908) (lf 62128917192777) (lf 62128917192777)) (lf 16577880279) (lf 900799095143333904)))) (node (node (node (node (lf 1335429) (lf 756683909751963664) (lf 1335429) (lf 1335429)) (node (lf 127555698237606) (lf 927851479636213832) (lf 127555698237606) (lf 127555698237606)) (node (lf 118211795902611) (lf 115458653700116) (lf 118211795902611) (lf 118211795902611)) (lf 136905708437688)) (node (node (lf 9597722763) (lf 95661404307480) (lf 9597722763) (lf 9597722763)) (node (lf 3825508373) (lf 1826864) (lf 3825508373) (lf 3825508373)) (node (lf 51133398229021) (lf 1098992666072973348) (lf 51133398229021) (lf 51133398229021)) (lf 3490077)) (node (node (lf 10134659219) (lf 100063074762780) (lf 10134659219) (lf 10134659219)) (node (lf 1026930679425286276) (lf 8560172030501967134728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 882806686598234160) (lf 7047274535) (lf 7047274535)) (lf 3359067)) (node (node (lf 1826977) (lf 9150512894450206359592) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 8117450174931155845132) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856913457) (lf 114362363281476) (lf 62129856913457) (lf 62129856913457)) (lf 13086851096))) (node (node (node (lf 1409392645) (lf 900799095143612432) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 954876376337989708) (lf 7315218445) (lf 7315218445)) (node (lf 51132995510293) (lf 93461709930532) (lf 51132995510293) (lf 51132995510293)) (lf 16443613405)) (node (node (lf 79174300680324) (lf 116553870163992) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107859607) (lf 630578717038575624) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 936839987327270950) (lf 1827031) (lf 1827031)) (lf 3457327)) (node (node (lf 10000416900) (lf 113257214492700) (lf 10000416900) (lf 10000416900)) (node (lf 8486466157489704943750) (lf 747674506507878412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 13288128560) (lf 62129453998121) (lf 62129453998121)) (lf 3375473)) (node (node (lf 303139) (lf 8264961095818015064110) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 9003001976861882023948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 8560226107782356140102) (lf 7718199347) (lf 7718199347)) (lf 927833893154439208))) (node (node (node (lf 10134560903) (lf 927820695592353808) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 1117012562409111628) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 120952453464100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023663)) (node (node (lf 13892706443) (lf 113257214492696) (lf 13892706443) (lf 13892706443)) (node (lf 8120639529) (lf 828737101985251336) (lf 8120639529) (lf 8120639529)) (node (lf 1925349) (lf 936842186350526506) (lf 1925349) (lf 1925349)) (lf 3440955)) (node (node (lf 84626873552489231146975240) (lf 783718699239850024) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 114912455614601) (lf 765688905688498188) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129196200) (lf 1062970465587003440) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408255)) (node (node (lf 8486322024707362447522) (lf 8043735274921919152174) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412361) (lf 6789167512429386874900) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114389) (lf 8560280157574954451026) (lf 16712114389) (lf 16712114389)) (lf 13087146060))) (node (node (node (lf 79791760605869320014209028) (lf 123151744991256) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7583703081) (lf 981902374027870294) (lf 7583703081) (lf 7583703081)) (node (lf 104576584825608357357895706) (lf 936856480001851428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375377)) (node (node (lf 82209907429036952849072136) (lf 963862685005709340) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1507488) (lf 8560054936911655288840) (lf 1507488) (lf 1507488)) (node (lf 7047258181) (lf 8707755008982864412714) (lf 7047258181) (lf 7047258181)) (lf 3195211)) (node (node (lf 85837127537679366701088780) (lf 1116985074618155048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291179273090748661770) (lf 909804095509233676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 134152364916786) (lf 1941613) (lf 1941613)) (lf 954870333050617872)) (node (node (lf 26940786647049) (lf 100063074943030) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 97866467393556) (lf 123709085573321) (lf 123709085573321)) (lf 9150697582724241866934) (lf 79172353589264)))) (node (node (node (node (lf 1335431) (lf 7379481334988652527632) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1117002666804346952) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 129752305074196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8255332411)) (node (node (lf 11476787339) (lf 981880382318559256) (lf 11476787339) (lf 11476787339)) (node (lf 1387139474911428628) (lf 14966931530) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 51132995575837) (lf 15838576676) (lf 51132995575837) (lf 51132995575837)) (lf 3440927)) (node (node (lf 12013723795) (lf 927851479636181020) (lf 12013723795) (lf 12013723795)) (node (lf 56630151028807) (lf 114358336749576) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257863) (lf 12348489776) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 1826959) (lf 8265105207707556298792) (lf 1826959) (lf 1826959)) (node (lf 44535388872717) (lf 111060070252556) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 120959433146436) (lf 62129722499121) (lf 62129722499121)) (lf 123156241842200))) (node (node (node (lf 4630683653) (lf 7600959357463881646096) (lf 4630683653) (lf 4630683653)) (node (lf 7315169293) (lf 1117005965339246668) (lf 7315169293) (lf 7315169293)) (node (lf 134705007206611) (lf 936842186350477348) (lf 134705007206611) (lf 134705007206611)) (lf 137455329968348)) (node (node (lf 9664831620) (lf 954873077803057176) (lf 9664831620) (lf 9664831620)) (node (lf 828762948696850582) (lf 7674476113383164837896) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12986944728738600452128) (lf 1098969576328527910) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326257)) (node (node (lf 14228299908) (lf 1117009263874179100) (lf 14228299908) (lf 14228299908)) (node (lf 40136939708425) (lf 828739301008506892) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 990902974870536240) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506545)) (node (node (lf 1466531) (lf 1008901980485533742) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 81367081975828) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 114362765934666) (lf 16443662515) (lf 16443662515)) (lf 95668450836526))) (node (node (node (lf 13355835527) (lf 8265123208911926280208) (lf 13355835527) (lf 13355835527)) (node (lf 96218677297294) (lf 8265096221399022469198) (lf 96218677297294) (lf 96218677297294)) (node (lf 12618104422856248573974) (lf 828760191729549348) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034785)) (node (node (lf 1187857) (lf 116555749425176) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 9127100424) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1062942977795948586) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 9150368779262130241576) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 128106595131529) (lf 7305676342096147333132) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266891) (lf 1099008059235991600) (lf 8255266891) (lf 8255266891)) (lf 107212047581200)) (node (node (lf 1384489) (lf 9150593962542034059310) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 801722100888240148) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 134155988795496) (lf 2023543) (lf 2023543)) (lf 123156241973344))) (node (node (node (lf 110510650499205) (lf 819747494782369816) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 1004418174752014344) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1062957271447273508) (lf 120410684874907) (lf 120410684874907)) (lf 3490065)) (node (node (lf 114908697059465) (lf 1116985074618007580) (lf 114908697059465) (lf 114908697059465)) (node (lf 680003) (lf 936823494652854280) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 8707800044979138199594) (lf 7315693605) (lf 7315693605)) (lf 3457359)) (node (node (lf 10478164982626875768844) (lf 900812291967615016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 981897982089117834) (lf 1044912086343614476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 7674728341350577111096) (lf 1957999) (lf 1957999)) (lf 1008913528579162128)) (node (node (lf 57727112224777) (lf 1008906379606097974) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159329751240) (lf 7453367392674450538516) (lf 123159329751240) (lf 123159329751240)) (lf 13872528070710259515496) (lf 819734300642738192)))) (node (node (node (node (lf 1335443) (lf 783705507516235792) (lf 1335443) (lf 1335443)) (node (lf 128654538793122) (lf 9150512912042392404040) (lf 128654538793122) (lf 128654538793122)) (node (lf 8929206034056095482002) (lf 9003056024455457079316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056427)) (node (node (lf 13624500363) (lf 100059450884120) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1099000918718709842) (lf 1499191) (lf 1499191)) (node (lf 123160135155924) (lf 1099005860212703268) (lf 123160135155924) (lf 123160135155924)) (lf 3375401)) (node (node (lf 14161436819) (lf 113254932774940) (lf 14161436819) (lf 14161436819)) (node (lf 118211393167559) (lf 134149546344456) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 1098979471933243440) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 2214830097) (lf 981877085260431400) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 114358605185036) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991999184944) (lf 8560280149878373056580) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 5100560412))) (node (node (node (lf 13221568645) (lf 9150485859658302554128) (lf 13221568645) (lf 13221568645)) (node (lf 1351139264657915916) (lf 116555749425228) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 134705007206597) (lf 1062942977795899428) (lf 134705007206597) (lf 134705007206597)) (lf 1007735)) (node (node (lf 5301723147) (lf 116553870311448) (lf 5301723147) (lf 5301723147)) (node (lf 1107986125593821334) (lf 666607514862911496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709958095056) (lf 8707745999584586399782) (lf 123709958095056) (lf 123709958095056)) (lf 3359031)) (node (node (lf 5838921751) (lf 1008926169741606940) (lf 5838921751) (lf 5838921751)) (node (lf 57729796874309) (lf 9395535884) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1044949469739221040) (lf 136904835899593) (lf 136904835899593)) (lf 3424633)) (node (node (lf 30239724216359) (lf 8265042160611307880494) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 936830091722522644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 129755928952906) (lf 16846315699) (lf 16846315699)) (lf 927841589735833654))) (node (node (node (lf 1122313) (lf 1116971880479064080) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 1008919573745631310) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 11945787428) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 26939175837705) (lf 1117015860944044056) (lf 26939175837705) (lf 26939175837705)) (node (lf 67623924883483) (lf 6567788562548890320904) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 7674674290458467172394) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 6107144219) (lf 7822239234749645635624) (lf 6107144219) (lf 6107144219)) (node (lf 8560226109437932765320) (lf 8117333081340843999244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 8707755013380910923826) (lf 15906726091) (lf 15906726091)) (lf 878294295977984016)) (node (node (lf 57727112241189) (lf 8265042165009354391606) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388905489) (lf 9932505108) (lf 44535388905489) (lf 44535388905489)) (lf 16712130803) (lf 756683904919994384))) (node (node (node (lf 900799099506311300) (lf 927833887449874456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089971177395601554) (lf 122605478903828) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 1044943972181000228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424537)) (node (node (lf 114909770817673) (lf 927837185984806940) (lf 114909770817673) (lf 114909770817673)) (node (lf 1728707) (lf 1098953083654111240) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9003074050948594499626) (lf 15906709733) (lf 15906709733)) (lf 3277139)) (node (node (lf 516129) (lf 963862685006004264) (lf 516129) (lf 516129)) (node (lf 44535388921925) (lf 8707664920497642422284) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 134152767569976) (lf 7584210991) (lf 7584210991)) (lf 1116999919636250640)) (node (node (lf 57728185999369) (lf 954873077803057210) (lf 57728185999369) (lf 57728185999369)) (node (lf 1008921229322158224) (lf 9002893894868871446548) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13872528070710259417144) (lf 79172353622032))))) (node (node (node (node (node (lf 1106053) (lf 756683907336044560) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 116555749425210) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 8560226080294565445652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905641238713)) (node (node (lf 2885787659) (lf 92366493253656) (lf 2885787659) (lf 2885787659)) (node (lf 3422855189) (lf 14966636582) (lf 3422855189) (lf 3422855189)) (node (lf 53332555816989) (lf 13959299108) (lf 53332555816989) (lf 53332555816989)) (lf 3391773)) (node (node (lf 936836693155217544) (lf 1116988373152940060) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 117111478853765) (lf 7305793433487435923464) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 1044932977064558640) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 1319067) (lf 7822347321140702724136) (lf 1319067) (lf 1319067)) (node (lf 59928551710789) (lf 7453367388276404027404) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 111063828348996) (lf 16040911023) (lf 16040911023)) (lf 100066497314840))) (node (node (node (lf 1409359877) (lf 8264961079325340647440) (lf 1409359877) (lf 1409359877)) (node (lf 7315267627) (lf 1008916275210747976) (lf 7315267627) (lf 7315267627)) (node (lf 46734814781461) (lf 11140382756) (lf 46734814781461) (lf 46734814781461)) (lf 2056437)) (node (node (lf 5167620109) (lf 1116992771199516696) (lf 5167620109) (lf 5167620109)) (node (lf 101717107957927) (lf 16376389748) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 828753594659766310) (lf 778319) (lf 778319)) (lf 3506477)) (node (node (lf 5704458261) (lf 7516815388) (lf 5704458261) (lf 5704458261)) (node (lf 7896134315035445444742) (lf 81373255860236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 1044942872669356080) (lf 66528037642341) (lf 66528037642341)) (lf 3211625)) (node (node (lf 1319057) (lf 7379517380278345973806) (lf 1319057) (lf 1319057)) (node (lf 44535523139655) (lf 127552744914956) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 7748569368537659473990) (lf 7852679251) (lf 7852679251)) (lf 819747502097350696))) (node (node (node (lf 4764803079) (lf 1116971880478769168) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 1117010363385823308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990909030104334484) (lf 108856349163556) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056439)) (node (node (lf 11745239183) (lf 136347495530520) (lf 11745239183) (lf 11745239183)) (node (lf 31339772715033) (lf 765686706262540296) (lf 31339772715033) (lf 31339772715033)) (node (lf 942115) (lf 828755793683021866) (lf 942115) (lf 942115)) (lf 3522871)) (node (node (lf 14429905047) (lf 136347495825436) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147973) (lf 747674507178983436) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425576) (lf 15570108464) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3219847)) (node (node (lf 127005338443943) (lf 95665028431918) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412365) (lf 747678905225494548) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320661) (lf 9003056057440805912656) (lf 136905641320661) (lf 136905641320661)) (lf 123156241842234))) (node (node (node (lf 40134926082057) (lf 5100503064) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 1008922872280514644) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 1062950674377408548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 82209907356971112272592904) (lf 92364077334556) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 516151) (lf 7231889363602151653384) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 8707746001783609655338) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 51129237069837) (lf 981877083783774248) (lf 51129237069837) (lf 51129237069837)) (node (lf 50033081294923) (lf 828739301008605196) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 120958225186866) (lf 16846250155) (lf 16846250155)) (lf 900827137522073616)) (node (node (lf 57728185999399) (lf 963870381587398710) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750363153) (lf 7231925398996240449556) (lf 53331750363153) (lf 53331750363153)) (lf 16577880247) (lf 79169937670160)))) (node (node (node (node (lf 1597573) (lf 9150341744470226436112) (lf 1597573) (lf 1597573)) (node (lf 127554691580040) (lf 954873077803089992) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361361107) (lf 8117513229723985657876) (lf 133605361361107) (lf 133605361361107)) (lf 136905708339384)) (node (node (lf 10403029131) (lf 900815587817930776) (lf 10403029131) (lf 10403029131)) (node (lf 7852204069) (lf 14966734898) (lf 7852204069) (lf 7852204069)) (node (lf 53332555767885) (lf 14093533220) (lf 53332555767885) (lf 53332555767885)) (lf 3522845)) (node (node (lf 10403094675) (lf 5100748828) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276495052932) (lf 7674737322161552801800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 891813885987192880) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 1269911) (lf 8265096200508301541416) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 8707745985290935238668) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856716849) (lf 8117504248913009967172) (lf 62129856716849) (lf 62129856716849)) (lf 113260637044760))) (node (node (node (lf 2483134469) (lf 1008885487811117072) (lf 2483134469) (lf 2483134469)) (node (lf 3288637453) (lf 981897974504865868) (lf 3288637453) (lf 3288637453)) (node (lf 64327672045589) (lf 828755793682972708) (lf 64327672045589) (lf 64327672045589)) (lf 2007277)) (node (node (lf 79174300680324) (lf 7516667928) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669479) (lf 6272523563778688778248) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 11140464678) (lf 1827023) (lf 1827023)) (lf 3522863)) (node (node (lf 116558232961156) (lf 981901273039798300) (lf 116558232961156) (lf 116558232961156)) (node (lf 1646665) (lf 765688905285795852) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1062958370958917680) (lf 66527500509225) (lf 66527500509225)) (lf 3441009)) (node (node (lf 319523) (lf 819750797209681966) (lf 319523) (lf 319523)) (node (lf 114912858300615) (lf 8707908114877520871436) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 127556637229126) (lf 16577896691) (lf 16577896691)) (lf 1008898686447255592))) (node (node (node (lf 11208302727) (lf 9150512881256066826256) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 123152819290188) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653250196) (lf 127550328537124) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1958111)) (node (node (lf 11745222791) (lf 963886874261880856) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 882780298319003656) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 11408900138) (lf 1990885) (lf 1990885)) (lf 3473723)) (node (node (lf 10330320810210796666888) (lf 7822203205952626606120) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 128106595147913) (lf 6567806579146423091212) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020815994978472) (lf 1098999263142838320) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 8265096203806836424750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434569) (lf 93468420816916) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905641205973) (lf 127558113624156) (lf 136905641205973) (lf 136905641205973)) (lf 1008919577168183374))) (node (node (node (lf 92918464454791) (lf 7516422168) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703057) (lf 9150593986731289870426) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439179) (lf 13153894436) (lf 121510733439179) (lf 121510733439179)) (lf 3408145)) (node (node (lf 82209907429036952849055752) (lf 981877083783626780) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 565315) (lf 8707628889501600137224) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 8707773023381373927466) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 10478164982626875818004) (lf 900812289551695912) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129207314800843) (lf 936825693676109836) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 8707854092572713254962) (lf 7584194661) (lf 7584194661)) (lf 963877532305375248)) (node (node (lf 57727649128485) (lf 1116992771199696950) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858284177) (lf 8560090972305744085012) (lf 114912858284177) (lf 114912858284177)) (lf 2039929) (lf 1116971880478343184)))) (node (node (node (node (lf 1204363) (lf 783705505100316688) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 7822347338732888768584) (lf 3959808043) (lf 3959808043)) (node (lf 8043744303020015894674) (lf 134150351650836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8255266875)) (node (node (lf 13624270987) (lf 1008901980485435416) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460663029796) (lf 14966980688) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 15101305051) (lf 16375513124) (lf 15101305051) (lf 15101305051)) (lf 3490079)) (node (node (lf 14161207443) (lf 954873077803057180) (lf 14161207443) (lf 14161207443)) (node (lf 43435608825863) (lf 8560226073697495678984) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257831) (lf 990893079265738800) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 999887088542466190) (lf 963862686750916648) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132727140365) (lf 8117477196528920117260) (lf 51132727140365) (lf 51132727140365)) (node (lf 70926084153393) (lf 127556503011396) (lf 70926084153393) (lf 70926084153393)) (lf 10939662360))) (node (node (node (lf 4630814725) (lf 8043681215233716191248) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279309082636) (lf 963886874261880908) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 121510330785941) (lf 11408850980) (lf 121510330785941) (lf 121510330785941)) (lf 1056891)) (node (node (lf 1171471) (lf 109958679560216) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277862) (lf 8707493781512778776584) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12987084341976450695200) (lf 101166210285606) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375413)) (node (node (lf 1237015) (lf 981902372551442460) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 882782497342259212) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1062960569982206000) (lf 136904835915977) (lf 136904835915977)) (lf 3539313)) (node (node (lf 335909) (lf 95665028284462) (lf 335909) (lf 335909)) (node (lf 113813078204559) (lf 828743699055018004) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 8117504252211544850506) (lf 16577880275) (lf 16577880275)) (lf 963865988708352046))) (node (node (node (lf 11208417415) (lf 981863891120898064) (lf 11208417415) (lf 11208417415)) (node (lf 130853629149350) (lf 954876378217087054) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804116164807) (lf 882803388063301668) (lf 135804116164807) (lf 135804116164807)) (lf 8657969249)) (node (node (lf 26939175854093) (lf 1117009263874179096) (lf 26939175854093) (lf 26939175854093)) (node (lf 136901614297257) (lf 1044909887320260616) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 7674647268860702900266) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 10330428900450345582600) (lf 819747495050919976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 128107132035209) (lf 7453250294686092181516) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 101167015591986) (lf 7181262891) (lf 7181262891)) (lf 89619861569552)) (node (node (lf 26940786663461) (lf 1116988373153480750) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434513) (lf 828743699055116308) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 134156257230956) (lf 8121147479) (lf 8121147479)) (lf 1117015863829921888))) (node (node (node (lf 110512261111941) (lf 92362869375000) (lf 110512261111941) (lf 110512261111941)) (node (lf 3959873587) (lf 14966390792) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675210) (lf 1098986069003108388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522833)) (node (node (lf 88520417976457) (lf 819750793317302300) (lf 88520417976457) (lf 88520417976457)) (node (lf 1614019) (lf 9127198728) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 127554758180906) (lf 7852564549) (lf 7852564549)) (lf 3539279)) (node (node (lf 270363) (lf 9150485872852442087464) (lf 270363) (lf 270363)) (node (lf 1053955576127045770) (lf 1062926485121531916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211051) (lf 8707746009480191049784) (lf 7584211051) (lf 7584211051)) (lf 89619862257680)) (node (node (lf 31339370061833) (lf 9150593966940080570422) (lf 31339370061833) (lf 31339370061833)) (node (lf 1008921229322158224) (lf 107762072190996) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 113643749955258445950943288) (lf 79169937702928)))) (node (node (node (node (lf 1597587) (lf 9150368766067990708240) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 8043735289215570313288) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 765703198936973348) (lf 1744981) (lf 1744981)) (lf 2056411)) (node (node (lf 1155085) (lf 900819985864507416) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 14967079004) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 1099008059235991588) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 1220629) (lf 116553870311452) (lf 1220629) (lf 1220629)) (node (lf 127007486189767) (lf 666609713080860684) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 909834881834975280) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 6509830173) (lf 9150566937645734903848) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 8117504218126684389388) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225344864161882050265136) (lf 8707854102468317904964) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 10939367452))) (node (node (node (lf 10000375941) (lf 927820693310636048) (lf 10000375941) (lf 10000375941)) (node (lf 1351139265060569100) (lf 1117009263874179148) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 121510330671253) (lf 1098971775351734308) (lf 121510330671253) (lf 121510330671253)) (lf 1007727)) (node (node (lf 5301723143) (lf 117653516156952) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 6567707497755597504520) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 8707755006783841157158) (lf 123709958095008) (lf 123709958095008)) (lf 3408183)) (node (node (lf 12282159251) (lf 119854284357660) (lf 12282159251) (lf 12282159251)) (node (lf 44535120437257) (lf 990868890009763852) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 1062963868517138480) (lf 136904835899561) (lf 136904835899561)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 900815590502498350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 9932406804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 8707854105766852788298) (lf 16309182643) (lf 16309182643)) (lf 963870386754863158))) (node (node (node (lf 13745036271621) (lf 92361661317144) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719401) (lf 9150593980134220103758) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553951430) (lf 990889780730806308) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 44532435656717) (lf 136347495825432) (lf 44532435656717) (lf 44532435656717)) (node (lf 11584834533905444192282) (lf 91268592222216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925315) (lf 101166478721066) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 6107389979) (lf 8264961092519480180776) (lf 6107389979) (lf 6107389979)) (node (lf 1044945627757707400) (lf 8560054939110678544396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 9002902918560800620594) (lf 15906726059) (lf 15906726059)) (lf 783715955024183312)) (node (node (lf 31339370061863) (lf 900819988549009462) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192781) (lf 990873288056373268) (lf 62128917192781) (lf 62128917192781)) (lf 16712130791) (lf 783705503086870544))) (node (node (node (lf 900812293645844612) (lf 954855485616750616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133052920774802) (lf 14966489108) (lf 133052920774802) (lf 133052920774802)) (node (lf 9224371956382669815962) (lf 1062958370958917668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473689)) (node (node (lf 720655664502898824) (lf 954858784151683100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1613893) (lf 7674647250169005228040) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 828760191729549360) (lf 16443580645) (lf 16443580645)) (lf 3293523)) (node (node (lf 221207) (lf 981877083783921704) (lf 221207) (lf 221207)) (node (lf 51132727140427) (lf 7231952416195958210572) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 7674737355146901635140) (lf 7449731119) (lf 7449731119)) (lf 2349039640)) (node (node (lf 89464347826477860678582308) (lf 116553870311482) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 123159329702032) (lf 9002902902068126203924) (lf 123159329702032) (lf 123159329702032)) (lf 13872528070710125199416) (lf 1116971880478375952))))))
set_option maxRecDepth 524288 in
private def p23140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c0c246918d2a0612330c6910309001633080048cb319640024ddf808610fc18742df85ca0b7a170c2e505c10b8e17282e288a712942294455894a11521d4c4a707510eb625383ac880f0f6c6ef42f585ea101a759c4a1096d12ce25084b2896b128425a4ea185ee3a8274fc4ab1d3d04d625581349d6306ac1764e8183623a02017c2f7005d3a260d98e889cc306947304e63834e398a727c2fb1c9d395e2df8e569c6f0bec71b4e1b80a2386a716c2e51c59391e17d8e468e8f0bc43a34e2b85ee38aa704c2f71c110f0625783c0843706cc10d421d83660872186c2f7061911de255847686170bdc185430f85ee0c3a184c2f706110dee17d837a86eb0bec1ba437385f60dca6f0c1b51bc10eee25783ba877312bc1dc43bf895e0efa0e8c1b103a107360d881cc83a706c40e9421f8366087a13cc1b504f109f60da827c883b0bf420e441785fa105a0e5c1b103950cae17c832a88cf12b42334465895a1192231c4ad08c509ee0da827a84ff06d413f422183660882196c2f906590ca617c8328864b0be4192432785f20c9a1bbc2fb06ed0de617d837888370bf420d445f895a117a230c4ad08c112fe25484be88ff12ac23f447b895611ea23cc4ab08f111f6255847c897b12a425e44c18952130274cc2f91d31105617e84149ceb06cc73a4e0d895a3832713c1b51c4d37c60208df09bf706c46fd472780861c9a757c09f01fd3ab601c807a9d57069c1764ea982a23a9e38b867d8e7e19f2752c1cb03a2146c12c4ea384aa033c063807a8d271a4c0c2469f8e7e1a7a384c71d0e111b0639f86c08d3b1aac34e4ea18a0a0c3a74fc16302693a76027805b06bd3a6e3288253032d3a6602d85210659364e06780cb00410c161778304981b126c25f483f87be20fa5fbcc0d085210945fb4c0d981a10c46c9441985fa106274bc65509223a4c347c19f0e3e05bc36b868e8977128425d454b8a2e152a74ac7170e7b1cfc39e4e938942067c24884b69d23145c2a34e8f809e00ec03d4e8d8c8e18d220cc5bf0831350e6958be5084e350a20cc11d08313a2e1af8363075e0cb2744c2fb0ad21392743c04f00f53a1673f8e809d07004c03d4e81809e074220ac4ab095a105273fc51f0a36194273ec2fd0226106273dc2fd083139e628580470a6601ac73bc7290ccf1c44333424b8172092a73ac569013a087a739c5870b061392180c2ef060139c61b1835f07660cb25d5cbab1b2e0cec6c04bab86820cd46d74b99973239c45c68387175539c65cc8e71070a2e3a738c38b17332e645cb839b170d39be1cb839507063622736c6470c1d39ae1c683891b3d1b7e38886de9bc714846f14e69825605ba733c4fd0a2e1872732c57d05d209a405c82489cc7031c0814e618942195c1f584b89cbf18743284e5d85f212bc256832c995b06a46564e5b8c0a1942261c4a90356130a72cce5909f213d46d14e5998ea13c463b4e57823a1072151c2e70545199633286da9cab00ac1814e5385f20154069832c9ca336341cf8b9c9c9f024c1ba483f87d60f4c41f46ab8e961aaa726c4a1097205b4725c7150d0f1d24343461d8c3a186c2724e49834e32b6063810495eb312465681db15e902c605880090169073e0d881ce9c8f024c1bb4de38362378a722cd3f070e34c2721c2d505d939062b2837706e6006431084e49c7f13fc2e685469c7b13fc30385469c7706040754107834e041a71cc15d08d937d625780d31be938de0498378877b0be412d83bd00b60cb271ac4fd1c6715742b9471b8e3a1c6a718c1a7020938be01f8def004138b630c815f05c138ae021830c9c5314dc3044e278b7e047413e4e25818e069c07f47478a1e012418d46658e8e199270bc1a907e637f26becc631c2e35f426984cf05260a245f88d57022209fa711c03f0259388606a80ae9c3f1c143a586789c3b000c36c4e1b89a2132c1a683289c3303dc0554e1798c6140c6bd82311a29385611a8c629c270a246be4e118bd6051c15c46eb8dd61d1436c4e0f8022002403e4e0d8bd6051c2314e0b8c021942704c0410619381e09d85d702aa38162fe8e038d021c743a14e018316062412d864d057537fe17381390bb20a942fe86bd0e961ce209ac61f08f504c609a800b0261020e04880aa8103020c00380809bfb12a42614df785f637da6fdc517040a0ab402b81d09bf337bc0964df78ad202741bb4def821e04340cb46998a6637bc34c4df58b120ef2373c4af0b120f02371c4af0779196e38886e68007196c37140018006000428681be9be71b8c6f7c7450e491c9e17b8dee8ddb1b9437646fd8716349232fc65f0df9197632e87269be314046f846e58cba1b926f8c2f706a20c326f7c50708860c3a6f6c6530bf137ae3a286989bd31c64339c7330ce5379e0a08145004137960a1813f0041378e02d81d09bc3044413e4cd596c22d3411a8cd496c308c4117822316c135c664a8c4b04662cf2588c33306822c422c8c5911a1216646b845918b2a16446834aab955628646ef883394220fac4194ddf87ca0f3c5184aab9556293c42283e714252aae5558ddd944e0f8441d4aab87b20f741e2884a94330f6c1ef83c9143100ce0298057032d00be020830e805b00b4017802500522c7a017c02d157600bc555402d804e00b40198aac9ba337745d4839d1ba137761cf839b1749) (q (ReplayFast.packedGroup 6 0x39ca7c8c5d70276115237ac1a501761bd425d47058bae04ec32a81a302a219e433e86810e0a1c5c3a18455097617f418883c30a460d727c7c5cd0c193e360d1806307ce1bda7c5c0c3018a00827c4c3f91bf93e1e2ed813d03813e160d38f8385b20bb27c0c13b0bae114a7bfc6c10d992c16365872095e707c46274acd959a2bcc63281ed1a312bce0fd81f518852b365798b0503de2b32717c091036638ba7bec09101653dee2ec82c90bed3de60cf815d090e3b267648eb29b7f0b246df4f77859204e42ec81c09eeb3dd411a8233189d3dd65ba82311681385670a8b6704622cd2633cb85045e319a7b9cc9b1aa208bc5d74f718bae3dac3a1871b0e1212ec0bc84529ae335c47b7cf6f046a08c45b84f6f9a9208bc5d44467828e119a7b6c1a302a93dae2eb85f89b7f04e45304d8997321c746c4839f1b7d045e08d8117032d3da66de8ba9071236626e8cdd11b293d9e1ab854c9ecb029c42f4ef991e209b44a14a618caa28760d18ef8909f001c00880b287a3213c1e88a2b07ae28721e8c3d107d22982427c85d109e0f3c41e472d80c61cb2791c2210b023c8a7accf5914e1297e52f8a7110ba0f545304a5f9eca0fac1eb8a5e9ecb216c1e9884e9ec7162406983be9dbf085c76f4f6186920d1c1094f5f81223d6a7aec07902093d6e2af82209eaf3d5c7acca53078e29827abc3df07ca28527aacf5510b621741ef88469eab3d541f083eb14a53d5653883e314a1153e13580a1166115362a684cb0a9d38ee0ce86750d1a38ea789c657034a3c4a6f4c1a51bd203b2330c03901550366204846281af056c172819d01b205ac06b80dd0d2219f40a640d98d121a1433e866101b205327a3cf4702c209e20d7c045035d3cee2c48f3a9ea709540c982bc9ea3018c0aa4f479c4e3d1c13d4f4f8ace087a7a6c123033605ba7a5c6810d893b8e77181749e930a2457e4f478b7a11ea37ac3ab0dea1c627a2c27719fd3d0e13b8e2c9e83044413c4f3f828e119279ec2fd05f611e279dc0d304b53bee1f38efa9e7337d473a8e6a9e6f004c0964eb99d7205aa79ac2d305d93cce2be81bb04953cc633e86909e5f0b94364866105c204dc13a82b89e5b10247064e6b81a639aa77dc2c31df53cae32e86da9e5301047504f279cce01ea792c19102090c2e01e830a9e4715a43714f218a3a0caa78fc32107753c7608881329c8b39146904f1b899a13742e94f198e0e1c5a78bcde505b53c5605d80ea9e2715ec05d8e409e23062c6fe4e658e0a1c4c25d4e3980ba0552396c13902a9019629680650b3e38e407746f38e1e1bca37bc4bb1d4e055a357c311075919de2be80b90dee1bc433b86af0e5a3992783c57d01721c4c38c86ab0ce61c8c732ce651e0e03aa787cb7316d20e145b64f0d871234a2785c5e50ca116e62dc86509e1315fc1244f07845a1682782cf05073a0e3468f4f059a4a0e2469a4f03881211ec32384629e0302e42be8e409dff157c10e4b59845e2d6277ec21705c53a9675285a09df706940318ef989763a9c0aa4eed81423bb277bc05d1deb06ec1074ef384aa096c2c1821e9de318cc777c1ab097d05c60ad81710d0e1c5425a4de99bd212ea776c26f0172085c0758e650d5619b2765c497097d11b630c836708d939860cf83eb04de02847308ecb0e32060433980ea9dd70c4c2ed8ee9827a1152773cb3b16b2088c5b74ee5807e02b2771c6890cfa0542770c0c902093b7e0af861905c53b7609b81969db7013c0e74ca18456328271dce3b02e13b6628b81ce9daf0f0c2614ed58af60eaa769c52106553b46317844e9d97067c7654ecf863a0eea31dc31d077e169632684648b3f169431d859e9d9b031c12c4ecb9cc23b2672581709d8f012c03d4ec582b605c2761cd25072a2dca760c09301653afe1c98b689d7b05c4725831a9d77187c23e423f814e15c411f4eb98d0e19ea75bc2bf05d93ad60d48dfc9d4b3a1425d4e8b86363a1638d87349cf338e40764e6b8b1209626a1cbf71a851b760768e390b45197e32f86dc9ccf012c02681969cab1454726c4fd0a8d390607585a11c7319dc39b4e29802201ea70cc061159137fe05d80ec981b311427b8c528e3f1b4c38f4751823a16fc13f474f85f63a2a3a6c1b11d491d2e19d8e788e9306c47424745833e393239fcbf71b3512de32a84b68e670b246ff47318952303238ec38f1cd5092e174824a8e2306c473342ef85de3952381c4a31c711b5e01c8e1889730bec720436d8bbe38a2124c2e904910c6e25084b8854b0bc418d41c185ce0a920d7c1af038106fe0d781be85e70bcc1b642a185ce0a82123c2e9048d0c0e177830286330bc418c446d894611b21d5c4a707551b4e36b86d28d8f1b5c36346af8dae1aba354c6d70d511a0e36b86828cef1b5c33b41858e3a061236ac71d0e051a3638e868c8ceb1c7433a46818e3a1a0235ac6d50d6919ae36a866a8cd31b5433440058e22001237fc7110dfd1c8e39987308deb1ccc37a46ad8e661ab2352c7330d491a8639986a08d771cfc35d47078e7e1c1a387c7490e1d1bbe3a486ee8d971d2436546b98e921ae2330c74b0cc11c363a5870c8e0b1d2c38246f18e961bc2364c74b0d911af63a586bc89931d1426446598e8a196237cc7450df119163a886448e431d3432246978e9e1912264c72109911a5639184c8830b) (ReplayFast.packedGroup 6 0x16a61f483dd149d10d60e482ba886707dc0fe8af2875302ec1ea83a8867316a4219843506760ce2219c5a908662c2419b8b0c8b5316ac21a85a9067116ae2198b068b5310d41a18d7e86730ce46c84435867e10d22c6c333067a31e22aac555050e0a4c6b2455598160a245f544c7898e0a241438bfe898f2fa41498d5e898b13146b9829317dd13161448287183910d61a083351b590ce61a183391b0510ce2198b1706662c3a219c33d06622c4a214c5b904fd108e25780c9032d10862438eb2882f21c40938934882b124460843f78342068c42d437b8806122c607429984ee0a62178c58109c90a9605d83d70af60eb20d6c091043d05a63248634824319547b540a98caa068c7328f80813b0a4c1458a80800b0014043d01314f5021625684ab0926121c520402f895212b42558921126e121449c4005805e0104283830f000a13bc5414005805e2a1c8038a9520022a6400282f1204202142d585550d2a06b45414085805e110c53f8507150e3ec454f9007152a400454c8469010a2a5c1bd8a77004e011c7ca832f000a1ca4084841f14e61704810849f010e0bd454687010df607ec33486e50a6614c47e282a50bae194c2fc858d0631021e8008a990b5616a4262844314fe3ec454f9007152a11a453985070b82408424f8f95065e021454b837b14ee2a340fd85330a62194c2c686970e7a17e41468a82810b12ac2578084800b00bc8008a99088629fc084841f1f622a7c8038a9508d2141c54384ab095e1bfc04384c71f2a0cbc0028a97010b0e9c09040058cce0104178837b14ee2a34023802703f6001403480851c41021e0848fd6806b393c54a402fa04a0fdc548802f150e408c20b843509da00d418286db0cba1b843358a9f08422a342cc80a9152e105407c8a7b010e0224544809d152902a601a8599152e105406a80f914f605a41ce80a8882f2a440178a87204613b401a83050db6197420b8421a04214c454181ef1519105e54c8a91023e105c2238a9f09562a342c98aa508423fc454a4417951a164c3168aa4882b12a425783fa81db09c407643f7950e0c44291835f152200bc81184ed006a0c1436d865d0dc219a436c8003006a00bc2768a8714ee2a4c1fb8fd5152d10164c3898f07a626421b5c6551ef10bfe52b8a6707aa214a090c37f145d01ae1e48988805f00bc0358a9108622a9a035c06b083e402a035c02f084e2a42017c02f083e133c20a85072006108a017c41f00d600f4750802f150629ec11a8aa480d7107c54384ad095616cc017806b1f7e105a035c06b14ea10a43188a7880d7047c016841f1ffa0bfc5418047067612041789021035a13bc0fa812700d61d2c331866900061cac7f182a50a62175c3298293051a04842fc86590e861b54219840509920dac54a442388462aa42148a9a884710bc2118a9c8b67107c81785b3153e10bc553502f953e108c54c502d84063a02815cdeb0cc540a60488220a04b29fc8098a7b1fd300fc8124f0f895a12bc78746e98cd21ba2210c421070a3fa2813c5051c11409680f80b2a0470ccc5484435886a16ca810c50d0a162a1a80fc01702594076088812ca0370e9c024501980763a0c09950178a1a01140f481bea02b24a42438a50a0272a341178a82952707ec54643f7808e0ccc27684a9095e0fdc06a8fcc950f12b42578a871d322a4a808c04f00fd403e1fd835ca01b010c7505009895212ac2459008a01716cc54c50098922292232fc5b50603044413f410b8602197c0855007895612bc72745f58bea0c6639e8696809301242878318a00b3a542fe4e0785a2381a801c4a909561272800c4390b65377e2828dde86f70d4c7d7409d895612bc04e856906f53ffe2da827e9ffb12ac257837506e60024266830e9ff70f1c1e988c4817f22ec1ef88cc817b02f405f86589caf12b42558e569e1303047844ff9895a233a582c31b14db3a142d14a6b8c322c147a14a59895212b425584af14d629b41e98a589fef02447fac55f043d3fce089841c8b6716cc20a4e5785fa395a7f8c4ab095e15741b94f0f80a20c9a782cf051e1d3fbe0d8820c9da7016c7694f2b9e5614c2565c049037d2afe36582e095772afc144828b15752afe55f829315953fb628a83289fd7187c23b4fe988d228e27f3c55f0ae53f962ae83769fbb383413e45538112154c7ee4fe38a160cec02383189fc30a9c0e841af8a1a06ba7efc50b067614ca7eec38f05e53f6e153827c88cf17ac2334fd9802e02ca2d6c0390165042e08585ad05e93f5e23482f49f6f00e47db4fd58686142c023853100d20f5c18c4fd3897e0ff27e8c50b066e16642984fcf8a1614c2376c6ed05e53f3601583050cca01a27ddc21d1f76086a7e5c6c10d213f2609d8f6b1f8f380c0a8406b808e01aa21dc5b3022610ec73d4fc5808e052c0354fc384f609e426b801303a53f062b4809d04413efe005830e9f7b148402d81d29f7713547dcc01103a538ae28083511c553ede03e801101593ed6028832a9f63141c7d84fb38d8a1a040a84fb1887a00ba7d7c03d06193eb62da827a9f5713fc2e94fa98122086a7d3c33b0a16011c1524fa58a2a0caa7d1c11302653e8601e835506193e7e01e830e9f3b013c0e54f9b87d60f4c41a4f99836606c412b45b98b7a16e27cbc5d904ee0b141504f958a0e38227c9c5c90ba2))) (q (ReplayFast.packedGroup 6 0xe407c8cf507b225d4059809319de0eec1be834919cd199e0d38d5f15de0fbc1d9907d12e906e60d38eab044608c406a84cd0996090413986b30372199c4798b01008200fc83784ff035a41e45778ce719f60d045778bd1024601b2607d051044608c47b784cd0996098c607858b205225444a683df19ea03e41f783b315de252c83ecced06760cd466dccfb0a02339a607c4cb20f216240d38eab1abe0fd460784cb14f23a6c7718007007e32fe7f08cbd97a20a1c66d4ae3997a32fc571507b95de29e45714cbf866a32fa580c0b31dc6024474d8a9c9587056c75e4abb95762b0c1438b00a0f3069c755803901663b8c0488e9b1d4505ce0b9817702e941de1e18dfc9edf41440588f6ea0eb1204777415782ae05e40a9507382563a5a594cb290b262caa838c17f02dd3a6e324864f0c9a3c1c74d506fa0de0a4c0d68cfca0df06b45e8506d84de2012835c26d04de1fc2067c4cb20d2033a729ce991ca609521bdc887132e23cc4ce837b1321033e26684cb0b160ca40678254a0d340fc02d85890b65419e2668a76a0c341841379056a0cb07e40ef8c28a0c7275c130885ca0c3418416782c50fc1418641582c30fdd417e407826f13494176443905b859e2692817c35d205d41663f981230fbd415e82b82cf058a229282bc9f90586237a82ac80d101241061e9880a9d0f262c82089a09687015c0e84aeb97562baa597cb2f16853206175864f1d0e01ec7108e6698e311440a44c59899a132c7318c7102052eee6408bbb05163162828cd71099a4142823d04718e9414e04780aaa0a306b4702503381f235c2400d03304de098c1368800809b193403f82db002609fc026501180723b8a789c0c720223c4a827cc8b04662cea826c2bf05a641241318a2b116e289c825d01713bd41264de89c1111e405c4d35047844e30c2822c0c91c61410e39b897504be26fa39bc26304da252a354c6a90e6d3e6e19d8b38990b3e6c5f44b0f961e321463a8385193141061e38982a07f016c0e74ac5958a078c56b46658cca01b2783c0571e0d40f602080b29ee73dcc56a4e05992a089c61b4c7f9782164c5e1472d8bb238143964c3da07a31fc1138c3b067630ca584c04516112d0e61e8225168536ee0658dbaa07b2b6481dc227158d2cbe1198227165d2b6e55d8adaa073213442c9037878e211281acc8b044e30d263ccad318f231b2588c5c3024e305a585cb1916222c2a710c1911c420952819d033101a097c40e503384c209ac4a950318fda098444c483b907609844df502f867225d4135883aa057068c25a87170cfa05440918947202e2432812c829202f068c80b502184c2275c4d788992042274a811c829034616a480b4efb82723bea810c1a5202f176409c8655202d330e810880d1076097c661881ca0430984135895312ea330e2c483fd06520ce236fcb1b1ba6366436f8cc2981f13342658be91abe0fbc607501789761c5c805c67d0d821cf436a8151051617e2604c66300d1301e6048c06a01316241fa437b82460dea803c2770da9400e1fc84c2a0032eac58c4f2b9b86164c6e24c838b123caa60dc3f1190530262cc85951835301e6048593180d3ff61fc83389fdb19343074f178c9a3c5c01082bd0232108a7ebc52f19253f56004801100fd3f1664981e3184d0136027804d05793efe32a8fb1834612ea7cdc1d3000e015c7cd4e9d9d3a07427d0c3ef02093e6e77184229eeb0fcc6414f7383c2309a05ac03f01693cfe1f884c29abf13342658d5e9e5716cc00880cf1de53c4e03f80111de53c1e15681d09e030ecc02d83289dc7023c0594e95992a164c6494c7f993631fc56c4c7b95aa31bc19a8c7a98f30cd463c4e65808e3f32641c1a9099a132c6568c829c4302647794c7f867631fa70dc65517d5303e607858a9b9f37546098dc9851635a26ddc09104a936b60918d919d5212ea6c1c15102fe05aa6bfc13702a935ce3278df897d32fa46b2c19301fd357e7248c83820a31c6064858a98d739dc0344c1d8be6375a607c1ad1539302e0918bff83363b8a5f7c64d0c112fae80284ba97d31334265872901fe108c063858a962717642fe4b0f961e31c41c58c6a961f0e1c1cd8c82961300ac5844b0d869e01447f6435786ae0202584c0690cca0bba583ce9509752bce32985d91553166c2fe873d0e5d2a76063825495371c64391859a952f0e4c1cc8b36952731b41cf8b3a8e53061c0c880fe8e4b045413e46df80560d040229017205601a21d8c3b11c8d14c602883288003143419e85310e4a1ca46f586df00020c0a543cf2b06052a061d98e1a94f31334265824f039e00441104a77849e08721dece5307791bde0d186f694eb09a4780467784de19da539c26f1e0d019613880648deb0f5437a4a419eea3dca4c3c3d71e251cb60d0872c8cb3144432c4421833e1082236c3e51f35057e0af846c896f128425b44358caa1cca01bc4fb006d050e0a184349273125480441af83d206ba01bc037060524de0c38191020524d60208ec08e972b340f581f915ad1c0623783788dff3bcc10d46fb8bd63cfa372c5110a26194236dc5011f411b562ec82a28d2b024404682588cd736ec6e784691b91197626c84d10a8919662ac84fd09c918b610480808b67146419445ab80aa065a2d4c5a907ce0f941ec88448b5316a442c83db1085) (q (ReplayFast.packedGroup 6 0x55409c907b13aa3aac2c4820300e627c20aac64f136227dc0638e211dba41ea0a9c3f700ba069c75582bf04060b4c131815302aa01cc4ee89bd0b1227c61fa81a7156e31624eec1390ca636fc7b689db8b32269e34087431625055632789a713ba16240638e2113b6065c1e9813714c1054e1318653034e3aac16983f704060afc02e806f09fa140c2b685750a5211b40a981390bb22c4c2c88743079e1a040aa819b1206162449541538aea14a423682630ca6017432789ad0b12031c71089f1032e0f3c09b83f502a511b61f28b8e87ef01bc28284fd0426083c16c8baf07ee098c137881f08da20f21fbc3f703562ebc5d88bc584c609bc5dd881497830fe425e4bbb8b123e225d8cbaf00de13f410781bb04260b4c282831704c609bc408846d8b1207142d98ffc87ef2ebc03784fd041e06ec10982d905a60afc2b6846d07ee2a6e137883c87ef01bc27e821305b22ebc2b682bf05a6083c0dd846d07ee14142ba826304de33bc40f885b0b1207141f28a9b0b660ff45a5446d8aea2ec4131826f102a20e4410858908da405a5d8c31704de209c1f281a303712ebe03784fd041e084c0d38c851abe16243198eef07e9105e09184169757056c571458d8b1a32225c8ce1f02a92e3e0d18a9a96fb050420d41538b3632246e3872f052619f40a94b4b8b1a088c675833319c516362c68c6c960305fc3a24ad3960207ec0f78ad2965304e436a4b17833e3b12585c47d08ee058473d4b01991207b458b4ae382722b2e0918a789553195c25d44b38cae12ca262c4c51781131e2638bba94f3066c75c81509153067c358c4931d79196e5e98223178916463298aa88a7f2eac58543178a520c5a287c341067631a218acad318da0d0464441bf824605ca0dcc529153501be26884cf20a206e47b78231045e143c29f807900de2b2c0638eab034e0b4c104820304f62a740df88b7113e0c545be827711510c5607c907d050e16446b141bf9ede2b2c29f81b91d56080c26580790b1214c4120850f20a208bc11880d503aa0c5446682730d6237ac57181be862b3aac10482d3099601e42c48531099e196c60785070629196e7558209210914fe828822304623dbc0dc84cf0a7e1504107865b018e093c0e18b61034e09ec6b98cbc8cb706e429f8541041e084c6428f6e8a7f414411182311ede06e4267853f018e196c0d382d31c4a35cc13d8a79041e093c65e4a79899a35cc27f906e8d3738840cb465b8426082c27f824f19fa0a3c670453f9ede14fc755450fa0a2088c1188f6f0372143c03c8541041e412482881b91ede143c03c822304621334265858b07de1a6c083450fa0a208bc11182311ede03540dc81d50996196c7018acb0482162413986b10d6a37ac3958a79040614c45718b4b0a1e2e42571c20300e62ade6dd80b294f3133c0d380c705a609ec0ea84cd09ce132c7248e25156e35cc83784ff041e093c7808a7919f52ade571820f049e2ada571c24103aa13fc280820519062b8c2878db30512357229fcf6f037214fc642820e956f132c5778cfb06762c046768f0119e914fe26684cb0b163dbc60d9051045e088c11881b90a0214fc55b904d034e0f0c6af4ab7899a2ebc8148107156e2e3c1d98b28975f2bbc5808ce7066a33d41d98cec95974144117822304622ea4266869ba05233e232dce030cb60b640dc465b9596380c1319051045e088c1188f6f0372075426784cb0c9e069c1698f7b17621624063827b210601bc10185311c42065c8428b4b175e2df45c885990a1e1a6c32d8315050e141c5958ca31bde31c43a3508581f237142cc8dd2a107083c824c24f19f12ec61319051045e088c1188f6f03721334265858b190a42141079049175e2ec41f889bd0a522752824c0f9205233d27bdc1a7099a13fc1048be91abe03cc8378d73807e35ca565ce0303720b6470182bf20a23dbc0dc84d10c9e420c0d382d32092031c565820f153a38840378197026e017483d80c70b12069c32b8a1d1eda0f0c2cc83d31eae1a0473189db0e8641f41498f7a959716242588acaa093380c0dc90511ede420c16982bf04c608bc1118231099a15d4642820f00ba4124842c3c30b322ec48148cfaa093068c32b8a1d209204e44d8504989622a6c2949048990b1334265858b034e0b4c1018c849597088c118820307ea2b2a841c1a31c0641441188f6f037215d42918209034e357c1e18a9b8cae2a6c25d50819632164c58d4f319e62054283fc119032d41f632780f91c5e301a83dc65707ca28727e7c1390cae28727dcc3d31b7d380e7558f6e99df1334265820f0426093c11082d31f71336e32a81551c0617e265fc3ed09852d7e0a382ba955f2abc5aa833b16bd2ec65d7859917452ca619a8b90862f194c399431597620a241498b7d1bc22ca20dfcb4b17220c5c18a81be99472e8c5408c0f975e2e3c1998b9096030d0c19f8cda9597083c1278cf50b3233ea53ccfcf19d9143e2878aca8dbf338c675833515d106e60dc8d708d67046413f4667822e106a0dccf6f20a2132c11882230372075c0f6907b20f2133426590291db6328a0dccf6f034e3aac82882230462035426684cb03723cfc2c5824120f22c040038041007e199c53c906f09fe1b7a333c4cb197e2a720dccf6f20a2088c11884cd0996303c4d089830372162c81480c90cce) (ReplayFast.packedGroup 6 0x134037850509fa140c26984d1099e133426586490c9e0b5431981530b1603241f78d5f18b201c403a8edb1ae63c5c77180170126065c23e827f028e1074226837b1b9e07bc7e24153834e132c0a98d5f20f231620a9c0c700de069c02686331d560b5406782bf0a0a13f428184cd082e2fa46b981ad089e2a74153872f02a626945888990882f0f0c327805d00ea2a0437d8df9089e27dc538894714d2105c20a49f7962227dc09d8a6293ef2c445308a66907719544d2415383f607b40a940cf834e3aac15f804d00de141427e8503019e27541698079041e2fa46af8c85049e094c6b986331075242e0ad8a7890770f0c2278555082e165a2aacb110aaa048c2cbcbbf04462f3a2aac931202e242a067c06f09fa140c3268609019d13160a185991b9d054e2628dc91939050e2aa8c8d177a0a2c62d40cf834e3aac026806f0a0a13f428184cd0996193c16d86330286162c06483ef1abe316403a8d731dc6065c154844f019e105c26285990aaa2ef2067cdcf0a5616640678c048287031c0378eab05b6069c27e85030ada13342658575028620ec7248e250786027c6b981ad153a0a9c74d81530e5e05642cb81fb134623d44c2849302461d1241dc143018e01bc0d38eab0c660afc28285030996017483c8103078609b44d180cf0cae1bda0a1c0c700de069c75582db0c66141427e85030ada133426585750ca6050c7248e250786027c6b981ad153a0a9c74d815902a614ac1e1844f1622263c47588a912f51ba60238fa70dd201a2397cabb15b5054e5c784c502463be20a1c653018e01bc0d38eab05b618cc15f85050a06132c02e907902060f0c54086fb04da033c37b8ef9130225a44ca80a702b604ec56540cf823e048c093844f11d5013603784fd0a06054c02680cf1d620afc39789d505a6050c41d90630e7e066c09189c10d8a1a040ab815100c604e441449c193e209844d789c1136d27c64148831138304e48034143809a033c0a1806e8e5f033c026806f1002050e2c489c0819f013403784fd0a06033c4ea81430e5e084c1068fb720ce41844f0481b903e4084812472f819e0afc0a1806f09fa054c026850313aa1cbc41d881f20c61cfc32a81231f1a408a397c0cf057e050c03784fd02a6013428189d50a0a16241fe8aab0e5e206c02e820f038a16cc19c904b1455050e267806f09fa0134067864d05a6050c10982ed00fa0624005827f057127864f08b3504462d424f0c22f044a30ba40fc85904c2274a39fc7fd04c22412067c04d02a601bc28284fd09962004040858907fa2aac5698975101a330c817831500c6001c067822f01062ad2026c15300de01347788eab05a6140c27e89d5034e0afc282873f1456289c4ef881f0bb2068c09c83c31abe316402e80f11ae6336c2e18a23137f18cc227473f8a0613f475582d3034e0afc28284cf0c92207c1e18d5f18b201cc0788d7304f618cc0598ee3002e024c23e844f08361cbc6e783d9067a1cfc51e481f8a0613f44ea8eab05a60afc1e88589190a083c02e881b8e5e206c4fc8a53128e04e4249902a903719546df86f702462432397c9f5128628243978a4e87a3069c75584cd0996162c1e883f5018e080c62c81ad04a901360378ef100991cde1128b368e5f029c5d543f784be274c4d789b7138e24140db82770926317a026c04d00de13f4281864d1d5606e630482da809b3aac0a982d5009a06e44ba825f201226fa0dcceab05aa01341e18153057e06e41fb404d834e3aac2678d5f18b200e402643f787ee26844d2898311e625ac32a80a70b1b056c45443f784be019c4eb89d3120a195409186f68373069c2c483f682a701bc0a981b9100216244e0858c8b3714a4579458d8372054c2c688010b120204037850509fa132c1fe8aab06720c540678329000e020c1178ab517420d045c4458d84da41b20dcc06f09fa140c3268609037114c60918150837306e403781530b1a3bc4298458d84da25da298c15303723aac15f826d1346068c13189550cae0f9425d85890e2e0f4433e805d02ae048c47a41b982a63aac2f781b905b511b602883ba837301bc77881b90b12069c0a983f787a23c4c01c83f518b10f460d383f51abd06e60a984cd0996162c39b8f3f099a132c2c58eab0ca617bc0d382bf02a601bc2b684cf0aea1934294846d037201740268edb001600e462c83c30b361cbc13f867d1df20af40cd8d7e8373069c28284fd1abe0ecc800415380de141427e850309960fdc02e81531f6e06e440f89d50b22162429890030b2216241e883fd0b1a0afc137885b1f9e20aa2c6ca9b0b220834127858d1696206a4eac64d05b2182a40fc64d05a6083430581c30b23098c137881e8373054c1fb806f0a0a13f42b684cb037206ac2c88bc4938318cc5e04591899601bc2b684fd0a0a0fdc0a981b91d620b4c0d58bbb0a523ac415f806f0ada15d440a85d90b220f0c4dec63309792056131826f102106e602e81b9137a20542c48aab04de20846df8838937b3edc2ba852908da05542c4853107fa2aac2c6881b845e2e820dcc57505a6083417681c3033205540dc881584c609bc40a41b987ca06e20aac26f04c6206a0a9c06f1de23aac16983f7057e3e1402e815302aa28a44f082630cae04e44e085891eae28720aaceab1f0a054c0d382d307ee080c15f805d04c6)))) (q (q (ReplayFast.packedGroup 6 0x1dfe2328b7d08bd1cae04a82208deb370c6c683331b511a5e09388ea8d27049c4bd46638462198a30ac6151c0919a60d181390371198e67a82231915196e3658692837f029c0df4617987a1856111823119f117c6110809501fd166e0f781d715c116360f68c9283c307ec0f081ed185115561118aee8a6b2d8459744a39f8e17e2226c4a30dd10f464d6827713690ec632a84ba83733aa425a40dd859e195406e414782460b3c32a8b011b2104a6679834119c501be0a382bc809b226412f8886804b0094026806f09fa140c26684cb07a23aac0dc89d511be04a42c58c85041e01e445b8f3f11b6195443788c5115e029c1ec858c82530f440dc806f02523bc41d84129899e0f440d38eab03720b4c063827b004a0134037850309fa275446f81d5057e035428284e700f2083c5f48f751abe06ec127809f1ae6236c1e18dcf0e5e18cc32a812910dd06e603784fd0a0619341e88eab004a0134443825f113206e42c488cd110e06dc27e85030a6a237c2268fd7116d113628184fd0a6a237c319886f118a22bc0ad844d11b614961f984bc889b029c32a83c711510f46012804d00de40c42c48ef1119a1fb446d83d510de02c41fd88c50926028437a40e784da098c439406d9b9e131c19d872e809b0134226855504c601b4037850309fa275401280e70762226a073c555089a3aac16982bf04c601b4012806f0ada15d407383b18b120f42073c88f112e166c445406d80de140c27e855513aa07540128505099e1334273844d1d56069c03c82bf05a6083c5f48f751abe06ec642824f04a6027c6b983b1078609ec319806d11ba231c43880e7116107067258b1680db194c04f826f065e19242ba8dcf0e5e1494094886d0f02218c3bf886509420b9c2ec86e91f2e21ac360847d0d2e3b8c30b861500461324331806c82530cbc09485c30382113c4694453827a114a094c65b025204ac03686690dc20c1463b822319d107060cf85f109761c5c360872b1f2e0704455817f11511cae450858d11391136137826300de13f42aa80250fbe113477887e1099e1fac31987db01621f9c3f1827b0926029c13b8b7a8deb18cc5cf4555809a15522cdc3e50b351556012826d0aa91abe6dd8ef28aab21ec442885f10ee0f7c7b280e78926195c0cf8ac281af1cac47940cf8246049c4994025804a0136778806e804b033c03784fd0a06039c012880113aa13f4400804d20ae418c40f80d70d5e20a409c873f0caa068c09181510cfa1c5c2aa8eb28d5f098421ac3e1138d035e82b881b20c5013640a859102aa0b0c80b89dd0b32017477a8434804b039c012804d13ea033c161813910b2162452e84a71286048c06b8a08809b01bc27e85030c9a18240264555892621120a9c4931305013606780e70b12009482b804d13f204e442e84a1128e048c06b8a0a809b01344268829206e405a026c04d07aa0f84519404d8caa405c06e890c804b1624067802504de212c02683c91085013601280cf00de140c27e815313aa09bc42d865301ce209c2aa82ed057e1fec0cd86ae804b155417682bf00de140c27e815313aa039c067865704de00942cc8a5f07a620944ee8ef70e65009607380cf00de140c27e815313aa15b42aa826f009a0cbc0ea82ed057e068c01240dd834612ec38a86870246364437b817f01ba05aa2aac06f0a0613f40a989d501ce033c0cc855504de41843fd885b104e048c329813902a2276c35746e985ce29aa357c5d902721fec09181510cf21a0435e87430daa17e414480b107f6210c0538b3a8aab0664037850309fa054c4ea81d501ce033c026832f0ada09bc830883f004b195c2ba80250ffe1554415468f8d1e0c6a012c657202e1fd441284bb171e048c38987151b221bdc3788687030605fc09d83ad02d600943744555827236b20a9c0e700de13f4281864d02a606e4176415380de13f4281864d0c12054a073c0cf00de13f4281853501ce200416986af0aaa418a357c5910aab0b3c6be40e780de140c27e8535019e16240738199030e11340a98555059606dc1758c628aab19242ba880d134226944c588f3014219541ea81231ef212ec37a899d0e2a0d9423e8687090205ca226c2d3082f070c10641538332033c026806f0a0a13f42ba906b02a6194c1368417089a048c16783d309761bdc38b871300ba19f4378815103060eb4188900e8a6b19341bdc2d50c15039e2c480cf009a01bc28284fd0a06133c2ba82ed1c863cd429a85550d5e20344d089a513160dec05d865507aa12ec38987190de219cc1d6831106ba01740738809814a260a357c0cf0d5e033c2c4806f09fa140c267880904d640dc42649f7987e08945a2480995a63204005803b04fe050a395c26b0ff91abe13588588aab0bb415f8f351c8616242ba81530ca609b41bd8417089a0f4c25d87170e2619f437885550286047c37b815100ba060c357835c8aab0bb479a864f0aea0a9c1548e21032e02dc1d6831106ba3204005827e8a6b162406783fa889b09bc404441784de202a1bdc1a30342202a0a9c26d20bd033e026806f019e0fcc4de40cf819e069c75582bf01aa0134197806f0a0a13f428184cf09ce054c0ea82d300f2083c5f48d5f190a093c1298d730786090413d863304e61ad43958dcf0a6a113c2aa41539d5601bc27e85030c9a06e406781a71d56) (q (ReplayFast.packedGroup 6 0xf2c52e473382721ccc58981bb0e86225410743b1834a0ec2452c65515e5226e18e86fa912f047420d48958d0238e2446c19b0246360a445c1130889197e3a8865f088d218600680190159215e1fd835a909b0bb40c482ba903f193c08a907e903b03d475a4811835203241f881028ffb146419647f38b6a09f239dc0c907751ce61e4892a8e3f3a5443282870e3d165679585990b2a374a38fcd690b2635aa384c42307e91ba627f88a88d77195c39046a38312359233dc4cb0cf501b629f8f9500d91a6e0c48a9a8d2339c428c835e8cf713342c540dd8c92193c06e45f98ac20dda047c64f011b023c04681968aab193c12782510d35128e08c827880ab015419442e38aaa2b62122c563044105d6249897a82a702640cb40dd9cfe074a026cb7d01ba054c073804c82a72df40a98025111e05d413a889d09860fcc45484a282eb054c06e8b7d111e05d4012857504ea091444c889710c2223444586530942056c2ec82770dd241cc44a889309323d1c44e88910ae2124c6b742458aea098c45288db10de22bc2ec82770942195410b815b0dd241cc46c88d509323d1c66c8493118905d646f8263113505560c38f2481bb05d412f815502a609144d281a701ba23cc4b5819b0246085c0ad8983014e05ac34286c905c61864765899c848b1a4433d824502a5128e324864f0bf239fc251469182aa054c755888f01ba0afc4a389f91756282a33dcb7d04ea009444e8155019e04c414d45f98a6a03e410744a38a6a03e41078435909e074a14dcc15044e2f3a0bac15516fa24140aa8b7d13ae05d45a880dc848b06a4398417582aa2df40cd89d702a6274409289c7014e125475582bf177605d42e181390d1226bc33e873d111e055c2fd81fb12a505a60c48a8082a7054c0b4826104c61fb20b4cb7d02a61f7c137889882a705545be906301ba2df40aa8eb1057e200439f82d30336048c4e086c50d7e1a34365815304c220c4414821702b609dc16f4153936e20740ad80a102d5037606e826104be05545be84351d560afc0a989a112862824447821702b627d413b8b291efe0b7a0b3c0c900f23e820a9c6550346128475582bf04be15d40a984a30bf2176458886cd0e2e3acc24081671222085c13b86e916520b7c49f86c502b21c2409a840108123e0449d41678346195458887171d66120435181390bb212841748123053605442e0867902d21af42b68f771652090c12282890d22059c11e45f98caa24340918721092627b2251c6550346128c2ec8139109a24cc5d58a06894724341e889f282a7195475582bf111e23cc09181530e4110d640f86550ffa066c400864d059e048c3908481090e27c442b82d305da061c0c481350ea20ae214dc123033617e425187430e7605fc34686b902d608bc14d40dd96fa03740aa89d281bb05545be890516fa055406e8eab057e195409187210926271a06ec81d086a03721e8c655166905565be815504c609b475582bf07a2255448389b9111e056c5c789b087a32df40aa802507a2227433d888f0ca63aac15f82630d7623dc47c85d9027209dc36a86bf0d7a1b2c39c8f430bf224042e0849702d11aee7558b510246066c32982bf04c604c435d813916c2054429189a68d7726a42b88c148cf7009444e8b7d02aa09d40d3826304da22c4470853502462cdc6b9803f018602ca1e8cb7d02aa1aec4478eab057e069c13183d1120623dc4ee901700ba0f0c1e98105019223f21e8c88f1d560afc13183d10246194c4ed8721092626a21e8c9b5135a0f440ad867a8d772df4136826302aa194c75582bf12a2238409187210926253213ac5630439055613782631002164413a81551d620afc16988110fe62eac4094275859e09bc131827507be205a13ac26f04c61fcc0d188010c9a21cc55488150e2e0b4c35d82ed03120ae4409827502461c7c11182949777049424a8bfe976304ec2eb8baf859e21325d5c15b171f09dc33dc1230272066c0a88ae30cf608bc35c829496fb009444e85830c2a06b46b84b2b846208bc5954b61824621925a8c49b1ddd1c7e0cf815b15521c7c16f4b4b9c2a319a59bcc7f0462088c5e84b358ff605fc0928e96965f027c71249f190520b2441481390ffa27c40918fb2962304e42ec900a9603067c3ed4af38762175c8024aef83162b8616d82ec95b706cc0d881b51ea5035e83580d695a706f47c34ac38a22152255dc1b104152ade0f68ade8e1f135c26e858a82bf129c0af86190e1d2ad609c85d909452a6e0c981049503064c0814a71831e04d2535c45f08720d7a514c15b1cd1276e0d181390ca6405c0918599134e05424eac563205123363a88e0c8e43066c75987170e2a19f4343907102a11c3e3878720916314442a348a98a22151244ec5590ae5223e1698eaa90e70b2480b42f18b0a0bc2436cea7029d21ae007801b0165219660a85931825218e0d58f8290b70fcc03c8cac90b30d34109484d824e170c25141458816118c22f8145065120ae17e82f908bd16960c485a4904b0b4c79a81c31c01206e01c807e8fff0a2c62e47fb834604947548e928feb31f419a8c728fd70cb41af4639836606c454e45ff9f8a07bc0eb8cc08bf717fc31c85fa8e9700942b941f78e9607dc56646638cc640d23f1c0a711511f862ec8b1304ee2fac39c81790d7a1b523c0c3a11715) (ReplayFast.packedGroup 6 0x22b2150c8690542056c45642a1847a3e1443f826d1146069c16085f71126031c45682df0d9a1b0415182a119b606ec71045f78afa06f43568246847b228c0d3886911ae22b40ad82ed05b609dc16f86cd0d823e5c0dd823d0a4614a445a8079041d08f60d388d705da0afc45188ad04ee21a40ad82df0d9a1b0436a81790d9e1a94368868d0e7a194c2ec85f7117a029c2b8823d052605aa66dc137027a3fe40cb4cd9818e2a7412c81970b0e2d0a333c0d30b6e199a0a9c21b012a054a356c6ad05413356324864f0dca38f2669c2d51997178c3074a738cae303c1f58a72998706747764cc185960b3c4c2478d8f1a1e2c01043798aba0de265ec1b3112d2ff63fa8d5b050e2ff265cce5107320e4c5c5438199720e046da838f173932e66e28ba9070636f2658c4d5099a151a656c4d909a2151a26dc4db09a6151a655c4d5099a151212ec1b304b9328e7068de285e70df4179803686370f7c18d4c8d910e048c4794645858a09dc3224c8b83120bb255cc5e108bd173e09381a302a1171e2e785c709c92ace5598ab905122ab2644c1a71eb932060cf8ec8864b1454192416382c63202633c03918cd32161ac8f9f06c1320e40583e3134132060b0802098ff002480f472d85921cb263ecfaf020d31c60c8847e8c43188431184e498db03241df412f801a00740974c6989aa15ca03fc051069201fa633c0930041317e048802098af074c26b827a8393004c0e48278960b15ec24883d3160911565548f1908a90c6e32b831a97cf09fc02685b8977309d47e086e296fb125c25e4167834e059a5bdc5c50b960bc259fc5e30ca12b460d080611c0d016e02d8ad093ef27dc117822316c500ce01981d28feb2ee4149828917cd143e59f828916f50cce199850f0fe92b46290832886672b5c567833315a117fe2ff8b7c97732ee41458c56980716e413d45bb98322fec1c28c028b6f16ec2db865098b314141864c479fca37dc06582588b63145c0e845af8b6216bc3284c3f840a152a61ec5df0bba1392617c49b097930a62f08608983706847a8477f8c3e186c32386090b9a172c3bf83230c39304e2e68608981f195c0d283eb09752cce58f828b166530362e28608974b17842324b8195ee351c1a08d2283cf2e045d281f303ce30825ffc51d0ca12fae3728544978b2f142a64be99f3200846c9804f04b52f7e0eb81eb197109760d8825c97a339d412e49118ca624425e2c20b0a2e1512573cae71a4510ae2158d251a9e10c45ef4b819a322e04621464582f205dc32248cd919a3842495c65307ca24aa551c6470c1100160028aa2978314541a78548977b13f426a855b1cb6151a582c657033e2c125ddc24f16692bee27d8afa93eb15b44fa4b2985922ca253bc56314ed2d7e2f58b5e9757148481f469191b21a424dac9b515512e9665881d9189d146e28d9068970b0ecc2d94b8183ba329a5bfcb8517020e4c1cc8b7e97032e041cf8d74970b35e46bb839517092e666ca8ba5071236e25c9c1a9098121b60d1886c949b40545264b8f8016004c03f44078a2214042a443d98ac20dca1e6c3d9080e0f141e68a328d431a8433f4b7d9896351c0ee8cae96c313f42b94b47989629766a5829317b90f662038a4f078b101c1ec83c514b92cde2828fae966b013c5764b13870a2e4a532c48d0926299248ac09b08ea05921edc3db12292c465ba81dd168d25e61cb839d1a4101ae743897907be01aa215cb1117ca10ac5ec4b11885e10b46954897912e2c4248ac91512320f24489496782ba056c4b34a278cae3a2c2d041e183c2289a384c1070e521a8c3844897912e30dc1168b3c92f326041e98978962333e45d4822919290e061cc8381172906e60d181b8960f19ec44e49039206284a562c5051139166e51e8a3b07a628b20f0c1e10b362b1257dc4f309da326a579c4ef09ea13ec6d04aed8a36073a27ccc0d09f213ec6954ae9999e08ac6a44ae79a9610c45ee4ae595f207cc5644ad980163f62179c6eb05e52afe57d8ab5959208ac5724a9b95ee32bc540c1db189529b66968d23066a2bda51ccd3f04563332513caf71a8e07a46574a1b8a22282e27e854880ab1a6c0aa810508460152504caf7189607d46a34a079606318c0ed8cb6921b243450849f9878e286a47cc52f0a5a294a094c12915ce2bb419e8ae8825304a41a188f8912f08ac66a4665977e052c63142ef85de00ac3324045808e011465545bf8b7e225a4fac4f31cb127c66948d2f066a2bea4eed04f04622e8c117904e93b7312411a8b6e93af313c669822b1aa1274e1c083931a3d2706664822b188926e6623822b1995162e2b1858a936b195c5364171833e05c21edc9b507b60f3c48e49b5924e0f1449649b18d563c224d6c4871471269e1648ab49277195c49d493f801a0064059493b87be15c4752492b955214a453649118a52168a486ca19144d241e5b88c4b0452333a481c3d3141924062598e850b3d23f668a8d470be6352a47cc33f19c923de32b8ea4882b049420a41018312064c08048d985f20bdc1af4895823a112a369c2fd001e0bdc00f812d088d1b1e32a8b070241191644a86d482ff0b942ec82c504ee191436386d30daa05fc17048af893218d2358c1a50d611c765cc8d890e3a0e841ce8d8a8d63028c35848a980c6055a44acabf0d7d1ab635686c28797))) (q (ReplayFast.packedGroup 6 0xd3c3608223045e2a142cc8b9d1ebe33c2542cba71ebe33da513c80104320004456c04d098b1bf412b4219869e0d34028821900f600e40058e8f0002148472e8de30692334c5f3862f098a26fc45649b1982e2efc1448bec91a739cc272855f04b122b610c8e8f115a234c437c0cf025621ba469cb27045e2efa456c2191d1e0d3442980651266048c60280e1164d1ff64d08991110e1054479421984323aaa2d0c5e31f1d0866000807917560c8c6f1852103620d3c17c82af0432005c2d08ff51d990c8e2ac855f1d99086603c8de3055e2eac03a80510a4206c41a6834f05f2008410c83230b4301341de860886471a5473141f9915a388a047cf4f0ca100960288eac8003289c1a68f39144e2bec06380010a4207e45428f0700ea26c41a6805105f20094010808f11a6398a047cecd0a6a03dc04742198432160c7664025950a289c57d80c70002168402885211cba045c07b8d708003289c4d8805100023cec12d864d0ffa160c012832295f72a140288ead1ae12bce4c583d513412a160fc807904062bea513c34f069a16541a681f9144e232c58b88870f222a144b082bf062201745978af3132d2cbe0fc8a2711962c5c5428051000212b4005807b034e2cbc4d288db022e03c46b84b2f8bde0b6a58bc1f900f2289c57dc001002e19846b84af38bb604ec5c88ee8950b07e416981f9144e000453e88cb057e0d34188805d110e265c3c882d50d62269253ec06f023b0474706479183461e42513c2031755103620688da936306c400e800091b7050435448d7812a025c2b54371819a0dc242ecaf315f631d42748c72877b17142e584e483f30d341a7805103f208342908e5d10ba18447c1818b19a6183c7de864d0bc217741de82590b963a2242ec34f069a16540fc8eab069a130c42e9063104a3ce482b8a5f18c208c46bc485d869e07e475588d710ba0e4a46bc20d0726415c0e18261059e22622f9cc930be6325a35bcc1d1ba50e4e6bd823118c5090e34a866083f33aac0288393069e378c6698eab069e090c01c88d70d6e07e482e48d7869a0d3c2ca46938d2621ea468c5e10bd60b6a1c9c001001601ea121c05100f500061a680011b8a08c46434001869e0d342ca88d111ae000464a822f1752234c30a400189da232c11883930466309c59e80010486234c61b43038a3a17841964031872a00c418148d791ae0d246cc48d7869208c4119904706922e2c469c1b300a20be401c8c5e91a30d3c46882311ba523461a78c92919f069c081485d8fda0b0c167882919962172465c34f0bfd078e46581e303de30aa465cc9b03ae3312464c46f089522d622081308dfb157c37e48ad807237bc07b807a9147228c61281e318e5228e0f781d7197521a60f18b408fc31a5405744638192030c1bb4413996e090c66f432385f20c8c0a08463082613923c9c77f1846078c632477f83de2f7a380c77f0e011e4626189a08eff0df41c48b9c8e0336d41ca8b948dfb3fd410e809504b50dc61b886e28d9f1a545f446c1990e166464941f983f207ac64946b7970608bc63146b182762e447c846ad818e096a354c5e108c51a9e2b883df0926289a037c5eb00dd1a7e685828717c91a765fe8c768b7f11bc2df45f7863a0fbc63641bd8a5206f22d0cca31d3116761d7805a8857135c2678544854304e47e58b28852f086c0668bb8845b056c38987150d921a1c58b822d05bd001600285ae848f12b4785423f883e04c421542398926231a11bc44f0e02112a0bdc507061d03be22e832c81d303a40bd80ee837b195c1f287e0817f02fc46d88c30792232a05fcffb017d02761c386fc80cb235403288d7037a234c0d58f8310fe06dc45e81ab013a1fa4137886901420f8c11f86a7097e120471d41bd813a1fa443481bd1179019645e809d0fd22354434806511a606f62498e6080cb2354329809d0fd209bc0de88690142067405888bd046e15c443f806514ea14ac45a88930b3e1cd433a80eb017623241f68df5174638d45d04237813a02c446a8653013a1fa413781bd10d202840ce88bd0ae229d4449882516ee18bc098863316f22c8c5b9828b091a2d947a388d0837b0f0c04e87e9098606f4469421587c21ac20dec3e11179027611b88d7013a08540d381bd018e2a7412c813111aa0134176823910fe0b6c0db852b054e2ed46278c4119aa08f61458c52847306f40d3809d042a031c12c88ad05da08dc46b88d50ca601342ba8a9d0376209410188a31c923e5c1e186c30e4608e42d042379f0a21fc04e8215034e06dc46a826d037a031c54e8e430e9a228c00985f704f231020dec09d1126085c456409d837a069c447887f046e390c0db809d009a160c61681ad0479027644781a705da21fc0db8e430262031c12d8259055e0a9c11e8695035a3d3c26684dd0ca2174c53e809d150908f646b887f036e389473188d504da14ac7b38c4e846f06f40d38e4311ae23540de888f10fe224c12f857d0ca614ac0db8237047315c445e423784721aa42ce41bd837a23520ffc6290ca106f64518869047a3e1443f82c104da06dc2fb82a10baa19042ed88cf052e06f444988ad02b60b7c36686cf0d3e1a94100823700ba2cba0dec1bd048e1a740ff4297895a1e443c985230a5a22d43bf86510c1230345bd85c10b96232414b8e730d6e26c444945f784ee) (q (ReplayFast.packedGroup 6 0xad412e86390f4a075c3b4877707aa1f420ebc1b5056a3e640d981b10c9a2b6c31c81d5001a3a8c57a879b04e21d943b0827703ae316a3cdc1b50eee1f243e1879b0f2d1e9615a863903aa1e140d881b3001a1f543b982710ed23a8c57a479b84ee018457f47698f0a0ad412e879b0ed21dca3cdc785056a09741f583d70f9d1da61e9876884bb034c2c4825c8f0b0ad431c81b1036609540c584bf10c218cc44b46f386ce1bca3afc56d112d0ad615a87b30f0a1d7c3dd82c90f9a1ed413b8b290d7e1ae43cd812305311d7e15a87b30f0a0b0c3db87a51f0a1d7c3dc826f05b20ad43d987b5036a3d123dbc2b50f661ed441587fb03aa0ad43d987b505b620aa15ac785036a06c403787b7056a0b4c3d282bf02761ed400e81b3001a06dc3cd812d02462ecc5da822512150ad60da81b119160ad2415c2771055215e0d08061029920ae0da82c1036e31523fdc1b70f6a06d416a87b304ee310413687b88f9b1e6c3c285c1036a00740d9800d024604b437587cd176a089449f8b1e8f9b06cc0da85c10dd60a241118bd48f470b64040477f8b1217e23beca51146a0f4c7ac47798a2e081c740443d887a3a82299c50d09de0774299477589f613b462747718c3e11fa3b7cb6d1a3e0e7c69b44df82962bda00dc4f70609003e465800f0036137c11085f48edb06dc625476b834a0fac53a47598bb61d623b3c49114511d8e2f182ba8ebb353404e8d3482bf0b94329815e8e5b194c294872c82bf15ec0af47598806114a3aac1a31b2105be243816e896f3a9c25b46eb97662f2c1448bd28da7278436946dd834a29ca369ccc7188608a45b3468f85822b4a335c3f507fe03241e0465d8bc618320ebc1ed03ae2b72309c54319a517d630a8ae91895154e2a98b5b045e333a2a9c22304522dc215bc5e3056d00c619883a700621bac2a945978dea0cc419e8dae884f3da42138d87071e2e2a268cb9909a2361c1c68b8a89c704ac2488631182113667098d56884f0e1c21344d1870a0e745ca4427873e2e52212c44b079f18c4223431381422dc217ec28f1a950bee7b981d7156d0be669183871a65079e323860c815b2fdc6cd8c17084e372a00fc59703cd003e05680c70036137c00782fb05fa1f3410f88cb003e11fc7718896803f006c26f821f1d9a193c0638ef31d56069c00f84d902ca065c783820310d63892055c0ab112d03b60d0806101d90b1e32982f8815b0b1c05642f981760f5c2bd82710a561b7217bc2af03a10b1e00d84df001e02ac3198199843e225a0c3c15b1e9902b605681990ec60bdc415876b0ef23bbc3ba83d30cae061c3ae857b19a6148c3aa81a315521c64391826d0b4506663bc81870eaa1d74777877502720b1c32b87550eb21fec369876c830f0bdc3bc882b0ed63e0c4318199030e1d543ba8f3d0eb2195c1e9877102ba121c091868e85ef0c4c415876b0ef20bdc17c877d079e32b441287631dde1dd42128856879f1df4189877910561dac1e7852b0eba20943b18eef11b21dd4212c05d0be90f3e3be83cf084a3bbc3ba44258eda138c26882f705fa1dfc6e68d9d084a174c6ec43cf8ef2194c189882b0ed615ec25382f705f20bf47778775088a23642e0805d079e1dbc23387630beb3ee43aa43cf85f60bf42eb866b154217d43098770862720ac189877d0cba3bbc3bc87670a521dac1e783fd1b851dfe248875886271de4415876b0ece0f3c17c82fb05fa1dfc3b783130f4636ac6d28da708d23fac3b847a39dde0ff2056c01b001e02b43d146138c2611da434c6530a562b42287c50f17591f3600d84df0c92087c12c47a391961e8a3d5c57b11ed1e8e17b82fb0e3a1f343d187ab036e153a3e6c2f705f621a43e688cb89a2137c2b947cd8e3a1f32434c82509a2137c2b984e3003e0bdc00782fb0e3a1e8c13780a104fa2d945988287025a2c8a379ced50de61c0a415c58905f20bec06983c08eff178441545b381a61b9a210cfff0ea2046409a42b985aa178c15c81891c8505be0ad819f0caa108438b87130e2a1cf436486871c5a05bc141828b1ed5146e6f18f3a83ff2a5c5494001800207fc028851b0b66031c040451b800207fc6f1877f00b63c3c28d8e6b1faa023a2d9cf3b0b66096a3fac50311a51e460d38e4283ff00040ff808088370ebc7f242198b6e106a0ffc219009a00043c881ff0efe1e4e16d8eaa8f230004028881b1ae11dfe28e85eb1f6907fe78781fe8def056c24980a719011b060cf84870d1d1a762428493091e24ba10cc0010d3a086407c8051170a3c3c32886c10c5214d2360c0011faa1a7410c8051170a3c3c2cc86508d3b14742f08fb48b33159c11045978efe41943c9434d869a075c434434d969207bc596421980023c3c02881a7103624dc0b48423161a0c0c2d986090c4e1942012c7f50d39000610c802500020d341a78051100201d40d3862f0c12193418180c90dc63b040814219804a0864000834f00a23cec181836b8c5e18220fcc5590ab61942012c34d0432232c513859900ea009402e88870f2226943d8831105f2069c755810320b60b6c7c586b114fa265a012c0250b320864465834d0986221c4d289a10caa166410c88cb000203c43608f5f013e014402e8311034623cc646905b06d6165c37b86b114b207e22ccc219144e166406386c1809a096a2ccc001069a) (ReplayFast.packedGroup 6 0xec2574777855e0ab40478099032d0dee2f1837a8ecb314c6a981f515f919961bb83750aca11ea2d5c66515a900be01785aa849300bc1244519805e14623b0c02f180507e601781f8843300bc10c408f805e023a0a9c02f02a51d560178cd8885300bc2144753805e2faa046c02f011916de01785b68b5f00bc2d74033805e00ca3a4c02f17791b960178b3e8d8300bc37245b9805e16e2333c02f0f49045e01781168cb700bc7334651805e39fa327c02f0e91192e0178e5a8b4700bc3cb4547805e382a257c02f1bf112b60178dee886700bc3284197805e065a0fbc2bf086607dc57244ab8f5e183214fcc5d053e309a1abc0f906ad12a670e901a893f013c1038ed888d70fac4c4446989ae133c2a4431982ba1b02043c4cf0a8d00be18c8a8f005e29fc0888e23010d00be0178aa705262a0a017c02f0c622a7a1d0c0071e6d0c660178a9f0c622a0c1448aa685cb1454196425d807604b20cac5170a910636294852d11e9021612e8a54806b0b94060865b1df900be1d08085005e00d408f84a911861d9425684a9148604ec2558a4902ba404c53c4085805e1d4c01a811f074206342558761010a121c52588c10cae3adc0bec13b0ea900be01a811f074212a42558753124a249c3b08867074212a44928657005e04ec3b28754806b0e84240864f0c9606540c684ab006a1d4c2348761095e249c2bd865702fa18d42b68867034623dc137826d04c60bb43fb88e711f603fc10186ac82fb12ac1d08923010a199c24f85c10b9a24a42eb87650b461b1c7b5846b02fa0c623b2c18d1d6d12be25583a108d2121c3b28a7e88d329fc1d084a9124a048c461403594fe00d472b8a8f050e2a0a01ac469095612bc01a4469953211a425583a112461d9609188c08ec30f4c49384871495199e1d084ab0cce120e24184911359120e4918483123d1d6e26e84cf0ae51d4e1d084a9095612bc5178a31090e24721d0c3a1152a0e14548875b0a0a3f9c3a9475b87422a541c58aa487433fc41d047578a0a15ca3a9ca8d1512088c54143a1895612bc7278aa5074229ea333c4a90956199c4988925091224f2333c4a9095624e426d8a3a810b021401745e58b1212bc33345db892e2e4a229c5db08a5104e0048e2884bb0f541eb8a66849300e4793414197561bea055c5e50282118203ec2490c7e3bf200ec3a11a51005600a81b1001a007403e80ab04ba1d6a055c0ab003a01f43bd82bf05a61d843a987650f121d5a055c01d00fa1dec0558121036206cc3a982cf08261f4203ec01d0eee02ac09081b503621d4c3c682b70ec20b0c3e8826700fa1d6a3c6c01d0eee02ac0908015001a0b643ad807b04ce1f4c54087c684bb01ec12e401d824209843ea80ab003a0034096801500321e7c3c647d58156218405281b50f9b2cc45b2828916f11f1e0da81b10f991e7e3e3879e8fa706d43e747d1836a3474621828919fd01f616c807d0a863fba03ec015001a0b6403e8aba815718bc05541bd858a06f23e7cac91e922bc23e6cca518420a2465a47cb82462c8a3e4c40908c1134e26984e10ae632f23e3c1b502462f945ea828917691f1613b812317a916ae02c85aa8f87028c71d47c181a200823dfc84f01fd036620480d9093229c23dec3d720811eee02380e318d63f422f2c45f0df6179413e42f582120bd2353c19f0d4d1ee6326860a8f6f10dc73e47b58342018c73c89108a3314645ff400f801e1fd21dec00f0779171e00785c68f67003c6334621801e18820b1c00f02c51ebe0078c3c8f5b003c5bd42f1801e0bc232cc00f0cb11ea60078f928f4f003c7c547a5801e38ba3cdc00f1ce51c4600787108f2f003c72f461d801e18723cac00f1bc91e3e0078de68043003c01044e5801e13923c4c15b0246066c2ec813904ee0a8c3c3c6c50d7e1a3435c86cb02d60a5411482de8b23164483147858f0a088c5ac4785986a089459d476796420a4c5b146cf96662d12081c00f00ea1b3c081423d847a31022aac6551f9113ce0cf8766806313cc018451d8c3e22ba13ac55504e905162f2814481df147407745dd8bba30323b9c0911e9d0dc62c0837087ef09b41fb473385921cca3b5c2c315c5051e0d181468ed30f34486414589ae05122d1c6551ee1136e24a8a6488cb39ac72942dd9472312215ac0c90dc50a8632b876a84bb136c0f04121856a06c40d98a9d0241075e29585a2832706c40f0417f83160bb2055c01903660034055412182420ad412e878507f5048615a817f024218e43b482a107aa1dda090c17f03ae0ad409081b1036618e47cc82550eb619340c58adb0ec20bb47c182bf0ea6405c3bd412183ae0ad40da8f990c9a2b6c09087b10f521e3c3d34121856a075c0bf82dd1f32193456d81b3036209540c9818b0f121f0c32b82ed1f060afc3c387c51f7e1c4c37882a506221dcc09084650f7d04867df87170e7a048409d828b0ea91dce0da87728f130ad40bf81b3036209540c582ed1f060afc0da87890fb21e3c3e54789836a405c3cb87890f1f09dc3b9c26f1a050b767cc864d15b606cc0d88255031609743d687bd05da3e0c15f878f202e1f4a150c25d0fa105fe3c282b504ba1f3c0eb87af0faa15ec25381b5036206cc31c8f9904aa1dcc3b4864d016e062c56d87c10f8e0b9c7c187950fae0684329817f04ee335c16e82a083af))))) (q (q (q (ReplayFast.packedGroup 6 0x16641580591bb50d0655782230e023e6c55643399ab20a1c5fd432993621e943ff8c9684e7137410f4227844e2f32123c241024201342c183bd0f71003e00782c3104108ce42483d310a1086608b8e7a838f1464194400f8fca09bc45b4005801e00146b8415f8fb604c41194005800a02c2017c83f005d051e2e38bee81df1594219402f87c240e2012c86d1f610016002800f104a3e1402686ad038e40b46b880f90b2a415c1c94005818e003c1078213038a0014012824f034e38947248667012240f43b9843301220cbc29f8ed30b3a117422b8247032e2b647ed816508ee18c40164025865e39ac02d8616800b3e14712804d0d2a40f410781c51c4a031c0d38f85009a3b343338695011e39240dd800f004a0fc442d8ad9005e00145a880ee805f175474684810936125c10c80ad144a288c50b8a0f13fa057c50f4025841e071471280c7034e3e140268ecd0cce1a540478e490386071c0dd800f03aa009401780050bda03bc1e7811708b610240b2819681df174c26681ac805f0134284802f089616dc2f68e8907ea115c373402f809a1a547a78509005e17b42dc85b7015a1c7c511402f8786027c1238e891d1a120424e83f50dce00bc0568a25144201940a38916804b01347668695018e090409083ef1bee2b6401280050bda03bc0cb8165035a18c426688610812174a012c04d0d2a02cc0118ad90faa21740638ecd0cce035412081ad09ba17b41af8457015a009418286e10d6a1c7c139423396562c7c1198bc28667180c2194059886210bc6cf400f801e016419983391d620cbc12081210c16209a19cc05904060b644564333904a01647c281a7009a1ab40e3902d05d90166007832f041e084c0e381c3038a0b64175804d068201642829027066639ac41a4333848204842af84e50c52091c3b3405984260b64026834105d6083c007832f0666277412681970c5218cc2198e7500b20ce43738fd28683274c7124333865e39ac02d833304462baa016c0250e5e0d046e7400f8482048401682d91f0608343058611031606ec0e38005001d00b601684bf0a0a1d2c46c804d104a418426281c7205a3f9c369474b927212fe0168241024212fc3f0874b05b23e0c707860b03163fd412c474b8fc200b41208121018e1d2c106860b038e1eea3a5c2030e951f8625f802d009a1f844168eb1104f090c4138784905b01341018257104f383c7fa482193be09bc41047e1809a00b435681c7038640b475547859cd62aac1fe87848f7724bc30844bf897e0b6431786108ecf09344ee8ff5032e163e00b8148897f12fc016807900ee0904090804d0b1e08340e381c320c21b4c126892f0ece18cc7fa8017025a113a3b3c7db02622edc1178b248e0330ec1128b408aa7154c59e8225186d163e026802d0406131225fc02d00f201dc1208121097e0b6430587e089db337c1118c62897f00b403b8079009a1f82070cc6104463372016c21305b20384016886f041e01342768ecd106e0962070c02d0a0a21bc10781c5038e24e407086330c5e11f45f784be898f088c11787668983373c39787bb098d12fe73582410242168c12c8303031612fc1fd836088fb0904090855f049e2432070c939041e070c02686290c6618bc21985d509da39ac12c819103161d84623847d01c2038e77783fa81c31f5c2608a5f0b1e40e407080e31565163e13786530b1e20fc413882f089a2152276c5051fcd00b6437820f0386084c4ed8a2705d60b64026883d0c5e20dc12c89dd032e18a43198ff51cea1d84219847d1dde002400b85d500b204b4373802d098e00946e7872f07fa20b4285870109d920de069824d106b0fe4517482d84de194c4108835106e28d4416483d907a09bc5154a2f8fae26f45554a2793b6083c0e281c304260b6402683630c663bbc51383630c663bbc1af82eb04b2157c4ee8197145e052400b821e946b15ec2264a2f863a0fea513c0d307f5277604c8ff493b73894437c21305b201344e980b08fb71f6c13780cf819e21bc03249d39fee3b323cbc629086513b60fd84ec80b301643cb49b9831e054a30dc61b09c90ce6371805b067103be077835e935b026c7f247959dc61ca2305c5870c1519866dd866085ef147c17b414b829630521a1cfbd06bd0cfe0cb879500650cf644e8256862b0c5419e8acf068631ca19ec33d067e2b5a3a5c0c706461d2a49cc3230ead182e326804d0ab20ef4305492f8b5e003a3a5c74b04b524363d785a292170f041fd48d9815e227434a40af808202ba276c4ed150d234e27e8fe68fd331a42a2469f8ca2074a11ec69f047911b6025846c8fb71fa4093812b0fb51fa63f481230ff104fe7ff827b027e0aea465c61d0c690a46146829118a522be4ee89db1a7d058e0b1847a90d718a436048618c4211da3b1c28d0522325a15dc7630576144c2a242899a96312c1448d048d3f0a4c34f482b8462089c61c47fb937234ba3facc4d19a208ac6a647d99696385468d44ab8b8e12aa16ec66305b91f5e773809f0f0a31241148ccc8fab16e413e47d38c4211f23e8c61f02c91f1e6258bdd050e34123d2c9b105260a1c6b6479f8aca171a3cbc45d1e411e365b48d210706347a239d0270a0a31f2238ce4513a634dc1be8d2886df0dbc3118c71078100be22b847108e610cc0178b8480af015c02981968ef7) (q (ReplayFast.packedGroup 6 0x31e411186de84bf07e42b9411d89fa1fa2041d02905b901d6326860c805b04747084005805a01d40418081000a00b401c80750106206c07b8ee30cb5050e43c897311ca10544b840058286020c03a802d000a3f5410d853482ef3d6c4ee80c3032d057e1be8b968107020c03a802d000a057c3d18cd31cda0834027869e82bf3e14041c0831ae205dc0af425781f203dc6fe4177805a020c00281771fde08342fa80f101ee00e44dc902901220b5a113c1150fa905de0168083000a013416985f501e203dc01c81b30ee626e481480910866065c26a84dd0f1e17b2041c005010600b403a8e0f1eb6154c041815f80ea3edc01640838106050e0028eff0aa504a61c98223045e2d52041ceab005a03c407b804d05a618bc3bd8761065101d60028075100205dc002808305b2050c03a820d0a6a057c2d08fba810701d40028801005a01dc0a18075000a091c2c88193059e04a416987d9016a020c1138bf282ef01d4058414380ea001477f8256825300b402e8005048e16440c981c70272010413b8b290d8a1afc34086b90d96053414a81770559039e01c9053049101d60168079028601d481981a7000a039c44b816902a5039e0d3802d000a03c43bd80e7016609b412f809111322414091829a81cf00b407c800501ce02cc7f4812901220c520a1c62f0c66098c70b802d00f2000403a80050f221d6c13d83f7067e0d0c07c80f11d823fa41dd814284c70134016807900e23aac314843305ee1bf40d38ae1056201d42a98261811a02ca112c225183d095e05885528393200c16187dc81af00442c7406d879e088c1178b5280ab2764459887314290106020883104c226da020c26f04c6204a016c005008201540208eab034e001401686a302a6223c07f80c50f2201343948423020e0f0c29a8629086617ac2f482f7065a078406b833f20860fcc12b89a111e625ac4d286550ded010600280411002083c03681c918ad0ab611182de838f20540e3406d800a01044008193005a083c1568fbb0c5e18a432881d30742131c36782250dd5010601681a701fe031439486a3084600140a98041086a01b48214435800a00b40d380ff018a01040e586a302a6041c1f98535005a00143ad86330c5e078413d833f06870d0c13189a1092e23ca1a1c8e1092e25421a0c34304c60d044484343949e231443989ec868326a443989c4867f25341318982808300b40028040864f27241318a52848f40c413782630fbd064e0c98246855b00141078fbb0a69091e81881230e7d071e4148261135d064e137826320b101b629a80d70c52071a020c1a701fe0314394820f03a6032c44b86290ca100b6002802d00820156123880080833aac0d3802d048e064c56c833f000a410c02083c3109e1e4402682bf055a3fa40f0842900de01541f8832700d9015607382570652268464689a5132e17040d185548083015408280410f4d064e090819304c61ec219fceab15b2213c19f83f3078600b41238791009a069c00282bf055a0784073842900de095c4d08c8d134a265c32a817c855b0bdc1568433011a1f44121433f834e1a6c04680b300820d8a18acc8d0535091e1698212805b02c40168247204e001470484cd205217d212bc263129225344aa88e112a2056c32987e2848f069c0168041127e213c56c80b30f4e02340828149068a091c2f0860914d605ea123c1a7005a0104059809115c23aac12b820e825300141318129180d016618e80e2805b02c400281a700b23aac4278ad904f2091c821853f00aa2e143c98fe9005a189c199424786be01640028ad904f2213c0e581e11c2e091c1f7879306063fa40738c130c1218c43fe826311c2254420a894e848f2b6449f81a70d360554082815308461e9c035803f0cc6050e319862f097a01ac0a140e781ce221a118c057039504a609188e080ab14fc002831500aa088c26a90290251016600281d5041e3e147de804d0a7e0cfc7dd8761109e3fa40e984cb09aa147c3288573048e189c30f885d0536016471b823101e60f041fa8b511446098c4dd423184620a6c01384c105b90cfe0028343041d0596121808d02c90b8e3148ee304d50b5e26a833e84d7194401942578bea00143148651086a0abc16b804d086508c617182312075091e31584328197062c065424381f603cc0cb40cb8e5613540194005819612fc002826b048601342c3824705aa3a0433085b68487032c00284bf04d6090c29a825700a509ae7668a9d034e3aac02685871c8640b206bc341045e0894380839306762b1a065c5830196013416a82468197160c12b84bf000a3b3412c80d7019609ac09185351dca0a6a12bc4bf0c5218bc1bd804d04ae0964219818b055e0bb2029c62900a5160e2c1859d0b6f12fc00285350c5218bc5f7805384ae096402981d08b3b001425f845d0161160e00284bf009a2bbc12c445d818e2a740d3874d0eaa001c3ca426b88ba09ac13687ec8a1321ec09188e6897f12fc28480b08a1f0bac3bb45098a12031c0d38791009a096c3bb8eaa8a1302c428480c70d5d14263b98005109e074225fc4bf1ae1091e2c38246897f18bc7fa8009002e1d6c13f812d0651125e05384930a1d11763ee826f110d074632881d08863088c1178b5716ba0e145a943cf8e6e30c21c9cb39044a30ca02cc059085e10b46d1823118ed) (ReplayFast.packedGroup 6 0x348c6968d33195e12a401b45699cc6127a112c01b08d605a449b8e63044a069c2118d39098b17fc03542259756089439d83591422284c2b48a0c88db178c262446b800a130c2ce803d00f6013c36d846d08d5171e2aa82c105960ae445045bd95ce22bc21a852f047a1d44225459d9ae2130c2ce45b7859601922d0cae70a5d167600d84f7010200543ad859d06b22d8432c855b1962151c319825d1a722b9c227852e8b3b006c040834f0b3a34e42aa836b0bfe178c6f1459d9a722dc46a385550a6a02842764597973a36d41c68dc0869b349c5ba83951a79078e0f188a3073e0d321c7c38f1e1a2dda1c7c387071d146e28d8f62871f0e3c5b4459185ee2eec219458f89aa13342a4458d908628c41eb8a4e8b0f2dc46a48583846a312a024ce1d009116064818a10810f135c043456987a634e2297ca3b10820fac51e446b8bfe11aa233c46716c107760ee8d26831b06344a3852f11e511ae69c905515e641543de846a8ab31e6c12d45559306201c1f5898084cb099413889c68aa725bc50a852b142514e6493891d07a6249229ac9270a5624a212fc50304bd077665481dd1889148651f897b0a5628f2289c4cb18d103866898d0d194e343c66380e11a2113ee0278f9d018e1d3227bc00b1d0513b6422852b108d11965d5852108c90a2e6a58d0505162f72263cbe1189e0a1c68344c585aa2132260c0050fe912fe00287fa8663001449d424d800a275a0afc3c302bd038619880e08197093406544ab800a1a9a11dc0050475125e2de827a86df16041b7435386a62cda245c6390029120e2ae823688ff0b2c82d44678ab21d2222ec00515d10e261498d1c87072dc469c83831a65006e00d878d1a620e245b7403196e2348c6a48d391a5a00c46994451988a34a411a8b68886b00145da8be3046a2c8a218ccb91b322ea41ca8dc487fb34ac622829317b10fde2c68b18860b1b64182429582be36dc5cf83891b1d057e14a815e879f0f3c5bb8ebf16dd0f3e1e78d21073e34fa1e7c399072a34a21c9c47f0f6e1f4a1bfcd4516e20e34699437d9a1a0e545b342df9f7a083a026c04d1a71057e16f8e6f02bd08f608f823c8687207c13c43419a7234b41988d22867f026c1ba433d80ae073a0f6c1ed1a29008e40d80230cb50bee6248bdb052635020fdc2fb153507be0fd81ef15a907b658181ed18c507660f881d915bd0cd60378bab08cd05060a0806e85bf363c7378b8c82cb03ec56c81648577121424988ee852b0e5c1bf8391170d09b61318a491476122c49242638d3a120a0bac17511ce123c4754175892205d212cc99b091a23c2123c1f7159908be43d898513021c144be4229800a3452112c6f50b2e360419b8d9680ff00f403f422396222cc20edc00516d231141148cc8822f12b408b844a838f13541964193800a3284610418989f6076c58440e186fa155c04583a70dda406a020c005008234a2036c005157d016e00287fb13e2010419a8ab480a7144c2f64041800a270200dc78d072a0df45b6400f920e0016002801b04da13f4007880102ee0cfc02082d5113a014a020c33f001e006c002826d02ee2004176818b04b21934317860c801f0014136800f0082081c27e833f06790106002800f0412006c13684fd1dfe081c12380410a863e0c7db81890da60aec16181c680830014007820904da3bfc11284ec801f0014136800f0a860134020805b040a131202dc041000a003c2a1804d067e05fc12c4041800a003c2a1804d04da006c12385911dfe016c15f82d3038e064c03680410ec209dc59486bf0d720a54111822f169d016e00d826d000a3bfc00785430b22091c02d82cf13c1016e00d826d1dfe164412380b5059e0b7a007c00504da13f400d833f023a218c16c820b068239ac412878507fa2aac02d88d901c2098c0074341800a09b408e82d9041614e419f800504da1c4427e801b002a0d0409883a10956074c2ac86e48683006c12385ab0446064c5e7433f84da234c002432782723ecc7bb40e7807238a407342df99be088c2d5426f901e018c4bb40e78dae039a136c06d1ae1093e13d84dd0359089600d8591059e091a036c0b10037001400d806d02ee023e755860504d901b66b8800500363aac03680c7011e1abc3c88225049e1de422e42259d9a1dcc325408f809a1a54063804d05b6096c76682af011d01b6755800500da1814112826d83f22d82112ceab000a01b430285f501222754047406d803600146588b61003601b4002417790d63932094c6c11c7901b665890290c29008e808815480373aac19f80050412041c1e186a305a609b41028f85009a09bc0d3834302620cbc29d854107e60d441a5841f064e0b7c0bb85730eb638d4319806d025218bc0fc85ed086227dc2228451022604b4011801b0db2000c3a3822516590b7e0d3833f000a082407f80c30d460b4c1368f85009a0b7c44b84dd0ad2023c2f6871d086e1182193c341064d015602a8a1086870014655811d0a6a08843958009095d0cfe7f4826c862b194c2fe426d84da154c0028eab041209b40d380ff01863e14026826f04350b7e0028f85009a09bc0d382090be2225a137ce25040e1ab2136cf85009a3aac13782d30ec209b216bc4f709f627d464f42ad89fe0a6e313875284df3e1402680051d5608143568fa90c2909b6317832884c7))) (q (ReplayFast.packedGroup 6 0xb34024407f85e20ee2038c3e3079500860af829500420e32027c4db126100e61e48a5480630f4c3d540238256049c4334021873a2c4a00cc0a70475000600c8081000203e407b8022803300c40008021012600e400c80050dae04bc078818a8073000403f8031004203c400081e300e2035c027803106ae0084049834f06aa00e456c826101661ecc04883bb020600146fe8ae705f60894070828b055209e2081c49f1bf601d40814093800201fc0188021012603c630382ec81cf064c65940938002078c078802100620d3c1aa8039000a045c71180930f2201ea049c44b0df6051a03fc0f701cd013e0c880f1049100c600280930002077403f81e30042013c07c85ef190a13342838bef18da391c01841dd812601fc027802108da00040f180f7007201ec55c84391851024e00081e301f20d640108eab01ee035c027846d1c2e03c401c8ee3032e07740ff81df016601ec048809308b211c43b8849d03d507fe2368bef044e0a2a06bc0f101ee1dea03dc0b301ae0982027c021000200e4027807b01ee390c327877309f507ae13684c08043078c0108792811b09fc38784288043008475581e28043001400081e301ee03c43bd8001004200642d6402180022b640f18071000200e407b80210122023415482b10bea097c14541e381ce000201bc2cf10f100060028001006e005c12e413381be0dca000c03700022e3c12e404b895a04ca000c04b000201c401b803b01fa03d425684d30041077e301836a83bb17345a3418b836a0a2a0b4c7f30233046408a8196828f389c14540ef8aa623e44c18529130901462948d46809713dc12e803680930b04453403d85960b0c4b140379ae218bc5a3401f8522345200ec01f16d20074692401f803e0e6c1ce8b76803f35341cf8b72803737dc1c7876e8003001469c80050002012c00d801f006e3ac4044806b059602fa01bc03d16ce310c1cb83991a2e346c6ef843d07122f5a00fc01b000200f436d804b00f6013c00f81688037006c0258eaa8037000401e86db0096006c209807b009e007c2c3837916fa1552000c04b1d5600dc02883cf0036012c000804901de104c2618383074e077c0f58f6303fe127c6154051803638d400040499c6a2dfa000c0010112014401b4001806e051c02480011ec62002024c03700960df41a6804903e605a6758838280932cc41ca8c44806f0014261804b00920e94044801501020cbc0b4834f1ec6127c01b81dd0a7a0bb40c583bf05e201d42da85c683bb01240448081090605a61ac83b70093006c17988cf01860e9a01bcd0d1886343c6538049006d014600d8147119e030c02841478036104c028cfe50861012e028804b010224dc0b484c3034e108c50c83c513f21da2077c001178213f41e7404b81de130c16a81dd0db6012c49b81691cc6069c7ce84230989012e01e807f0db6006c00a841300f60e9c025814683bb03bc16a84c300a2006c0ee893702d2398c0d388cf1f3a108c061846300d617e47f28565079e192c0f141dd81de0b5426180510036104c1c183a70a3611ac7ce81dd06b2181c30280df046e00142618ae700ca0ff413383950f950776000834f04460e540ee4147877e051c0bd8bee863f232422740ef8036130c077893702d2398c0d388cf0846118c03584d519623b6c2ff40ef898601440778431063e00040bb8358863f2dc41ca8d2281df0e0c36d803d08090146028808102d224dc0d3842309860e02028c01b00a2069c46780c301dd099638785ae81df05a449b8423074d037e2b080ee80a3037c261805105aa0bcc28d826485e7130c11a426792661fe41f5893080a3037c028901904ce181c1aa85a084cf037c16a82350a363e742ff855480a3037c209801b00a2181c1aa846b0829014611a801501be006c0a3805100fe10620a3c5610b0a051a028c2350826005406f801b06b201441da831f063a01ec01d82f30f3e0cca132c55504ca2114133881681bf001406f848382ee35c2235c4f704b90e9e6fb8fe5112d08d61d3858c81bf006c06f846b076e0d645b88c4b046a352423ec5051c650ede00d8051076e233c5b8807b189600ec11a8bdd1a920a4c3178d4a88d7130c03540df857e006c02e846b01be0d647b1803d0bfe013c59a8c6d00f5037e2618311063a0edc4678d4716e23d54276852b01be23143588a4488d7006c6fb800e88330efc01e8ec685e70bcc20ac4830b79101603d804f0bfd0f560db8bb4871b2e241c68d84874f20fc42283d514650e0e64183e107be2032148c291176a0a3c5f24381879a16021a0c21b112d0bce2978d4308320a2a112c5b70809006e261838308d6006c17986db044a398c6698f9d0b2a0e042ff898285e711ac1c1801b00fe1b6c7318cd31f3a1cec73188cf01863d6c179433782621052179c5ff00d61f5a112c46b0706006c03f86db0bde398c6698f9d006334e46998caf1a8e312c6968337203637cc299401b800a006c0188225068212a2112c22508d62c34044c0c9119d00c61c18d391a462dc469980890b22127c28b8c4b1bea2c341a08d2d00620e9c27e82f30aae11f46674591809e35c4007862f154616443084569822609721c1c0050ad211ac03f873b0db634e46a38d2d1a660e0c035877d074e14ac5194111822222522b4c01b08d608942a6834f065e15a4254cd391896) (q (ReplayFast.packedGroup 6 0x13c2a08226845f18cc058844f18fe3fd40074045808a3f32113c5130eb622742f6879680ff0c7403f41df8cca11e202cc467000201640ef85dd0c4a180c281801506be06560fc819483c73c144bd41df80b217741bd81df04f6089a0efc0590c12177c1bd8e9d17de18cc22780b50dfa003a02cc00103c618bc77882bf000218cc179811f016a18a463f81df1fea0d7c20d800106be0164232822e85e718cc7788001089e18a40ef804f86be1d6c1fd8059075e2c2c02741eb800e004c0f540ab8ea202aa176c4a1094a129c52d404f809e0b960028d4485bf0b941ad42cd8a861842163c00508a10ac600282b083fb0f340fe42c589161562160c0d11e3d032e0c880ca84a3158c12842b78c420e4a01ac4a700690ac60d1893a853f0fa43da42958c9210a2119c5770af21322042c2ff010a08ca0f5c32103d5012602484ba810b0fac042422f83c21344117425f84be32d2024c1a300910946128872a852325142468a6e850b0d2c1e04283892612144a04281823209e2136c35306a2083a135c19d07c6028c720426784f60aac0fc426587fe079c69c426397ba352c2178d4484b309641ff4261892e128c13540719bea2eac038425f978e0a4c61041e78b52079a12cc3451215094e7ed84d71fc109262b48444848f0b6400041eb83d60efa11dc12f065101e603c80008407080c0004239888a107411bc88b089d08d67e1876104a60d0a116c27b0651089e0988328844b1ca401941e783ce37741f183df107101560f3805484470b4c16f42118b4a37f20ffcf3b0d5a0fe20fec76907020f7c4fc41f39c4602d4086810f0485077613285d2809f098c0ee804e80e30eec1dc80d115d900be11a802f00e1070e0e1820e83e307c47618d3a83e325e45b4839116dd07b63f583f4812f025c7f2407180e2212c1e4903883d703343e041e78b5220cc50941e585760962070c4fd01c1078e1b18e5506b5077e3608e4c809f098c027826c83bb09b424484951279046e08d89148393028c07441a584f61c3c3b041958a321392008c1cd039608c4328801100261f420c9c843014224920c5c95f0586221201bc03711ce0284403416f84220092024c1a5160100f6024803c82bf18cc768414b85f235220a3c147014e02943fc4147923e0284420413f870a34da012ceb1004904f6328833c825f046413e410b87061552081c34b121503de32b8318816716242d980d317a101d668a84df17b900de05380a50fe100b603081a1058d00ae0028d38804b009401b802d00560b2c16688de805b00dc012802b059a0b2c46e8eab059a21c43f782391cc100ae01281b718c5009601b822920ba00dc1148075007a0094081888910be02cc016888100560a341418c5d0c6203dc43b402b90be2224440802b177e18c4140887717da03de0b78421110500ae42f832f026210ec20f85c90882110c18080f715aa323c6488c6f18ba121c249802b021503de1408d67092621ea059c03d119a1d8c05980f7192d02ce140828f1ada02cc60b4103806e08a403a82cf11ea3aac4078e610926330207bc285051e2efc62e80b3860204c41d0901d010e16e4183869080eb268c1678884807b00f444482c510e900f6167803c806f00dc3088e6d1fda02cc11485cd00ea04c407b887f09c6217a07bc6310315035e188845480eb2214161815e806f08a400280250a6e14f429180b300ea18042e68131006e1e0c442888710be21fc2d18b050f5a21f201bc5370b560a341408ac117da18bc0a581b5006e08ac1de8563179d00de29b853d006d01d60f380750dca1d8419483a10b62035c14f80f185020a3c6b640d792be258447189570cae1bdc4ad40b3800a07b457b81f11895014602b8ed8806f18042d140258452009401b80b3025d00de01280f1028d009602880b30c22148c03a81e7006e009424080d7110a1b9443a8005110e0f94259890110ee217c13b822c81af02cc114803700a203dc03a81e700c61b9475581c880a302cc01b8229004a06dc3b180f7177e07940988437087e309c0288c7a816718c4012405183b23b4a01bc22900a2334c2f180370c19014605982c10596227a01bc229006e21e4161813f12b100de0ca8228804b035c09e8193045200dc1238005004a0144167803d005b00b47ff8e10804b00140128051911201444434025859e11fc4d1899907ca195c09d88f5024600947558102806f04f4114803705960b3445c41d99c1a378c22f84610a3e2d0a0c9c54d027b08a406b81930279065616082cb027e227a0c9c19503b207c40f981931631065656a81fd03ca324c613819389fe065209ec0d7027a21e4161895919a604fe27f84690a92145c09f413d9d56005406b819303ba22143ee8887034a0f9c7368fed181e1c5c383860f0b96173437285d50bc21ebc43f887511023bac229813d08aa1d6443e840106220dbc44141dd9cda3fb4161818b02bd064e06b84ff1586189c2a3418b85861b942e6895d066e238a09fc13f056d057e669895e81af035c11441479afa2b342a58a0681af035c078812f9d5600dc07b81031112153444385291baa0a3c6494103859e09ba07bcb1d051e2b52078c2cb000a153416688b911be14b46a34037806e25da06bc0d70c22079c6be86c10a91038628a854881af001417e8c4a816721e416189588127046413f40498596) (ReplayFast.packedGroup 6 0xffa0efc50303be04c4002801e83bf140c28284fd0c66113c11b825d01ed050e3198eab034e141428184fd0996077c5518bef1f0a10cc00085e1028602ac1a1414383be13f42818aa317de10cc2f08f850002069c28284cb041214fc0f78eef006a113c0a1420981560caa0efc4cf09fa140c28281a703be0b4c00084cb000a08241f7835f01560cb4706875105110826002823f17020b4c0f78035089e25c20efc2db00d203d43bd823a826b089c52640f784260092020c04101ed04b60c18de8823f0ffc69c41138e2e19f409c82c30b9d043e1668224817302e42be8269053d03de1f6831d1e220efa037c13117b901061f6831d042100d60378fe9006a00040d380ff09a61e9a01ac001034e3fa407f80c902261ca40618041020e047c01a81df07860b9415d898311ce03dc4bf403580823bbc020806f034e221410489a305aa257c09c812d095e23c40878113018e03240cd8951131204d44b4899b12ce186401a4209808201bc15f85ef05b6221408f81a7025a12bc80e88f1021e044c05b80c701920cd40cd895105da2654174813b1e62057409a899a82230004082410d821a195c41d410d9342194c4d140e1834612dc0a8404189020104037811f034e0afc0988001087e0e8425780c90936043407980e1022206e616f8362821b0104098806f093610fc00082090902047c15f81070786043416a8e0d022206e44448885110e217c32983190932220a0dcc1b9132e269438289a0837312040dc898111e2265409d80a7181506e60dc86bb027623b2088c87912ea25cc35d88e4821b04c424d806f025a04c40d3810d095e0e8421f88b5008218cc16d840d0002069c11880c9018e0354124836d065a0442070c06f0412383416d88db025901060008041065e01bc0d380e118b212bc0798d7081c33fa40834041800204c420f832f00de069c06a82390b1e153430380e104e612bc09680c701921cac206832500810386197800101c20014536423980020d32110c599086507b61108567060101be037803b007e023e0d3826080df00ec037808d9f0a18bc019406f811e0b6c0988009007600fc7128729034e1a8c2118043001618bc3148633011a04f403782bd0bce3f9475d8238811f010c01d803f0e52069c3518423020e001c098808f0b9a30a45a8851303d909860628896841310dc7d1420785963db2041c0011f0a01e41308001040e082415780831e761ab40fe80050dd23124689828f1a81020e157807919562d841308001040e020c02dc1fd0bea016c0444083810622ba157c07901f232ac5b08d7084c300041048eb0840b08146e841dd8cf60772127c1a700f23b82102c2050f023662112c001004908161ce839b1751076e8408af6839b10cc155876082db0abc0e640fb833a028c0b640c58d4603fc0638152815703143df40699f0a00ca022c0691cee3f7a019c03303aa035407d80ab040a041c715822509fa3f9c2b9875b19560cbc1a582d31bc204c420f800503b613e402287ce844b03ec05587290d46069c0cb80c31c4a0b4c01981071c5608140ea80d502620894384832f0696044620f8273000a0b1c44b804504ea04443e7422587e632ac08cc221112d02ae07d81190a26069c16980aa8233083c07d86a30e52069c1698119032d074e21982af0d3d03ee7f4803280b7032479d80fa806700cc3518729034e0b4c712842303a500ce02d816705a600cc72481d2806700cc102805b05a6059c0d380f30652093c54e82f880b700cc1698224808301b402d8040844b3e1408e8cab0856069c130822502aa1a6c7188e4908461cac0fe82dc84c33ad40d38f8508560896079823a83a7069419441c5835203241f881048387190470d40fb81223c8a019c033041e0ca415381a71c920982055ce25038900ce16980ab0a2603ec394820f0386069c01940fb838602ac07d820f05a6037400382e28387389405581c3018e03ec3ad823a81bb03740e9851f0f2d0716112820e81330aa404c8196815702ac0d38223018e0b4c140832881570b4c0d3820f015603fc08cc0cb112d02ae16981a7041e02ac130832881570b4c10781c501e6069c19484a30232090c055814880830bec02042918c921dcc7664227844e0a420e3c0c50192071c231434d800a2e021a1c3ef0fd50c0e5f786090faa004c181433781be118a199c0871f550c8652b83c714cd0c0629b858b0c950bce27a82f285ff0634472891b0a56246216bc5290bf509ce16b8e5881330264139809285f3046417c42fd8e72250a17dce65097d0be6097870f0fa909264b7894b11ca25d4124897283df28240f783f685e70a0c64d84f119390a0e27784eb09d2327a10fce75043e188c23b42318e52389411842498afa12aa117cc9918320a1c6b7422789620a0c52641958e3e1f1a072c18301c9021623a83748037001400d889680ef0e6c1c38c0080b31dd462284ef1a4d013e027808500b201dc002862f03290216317804f0c6602120cacc4b1a960a241498f1d17b9021612489be809f013c02c80850a860d8a042c62f009e26f400a8059009e0d8c2a0853b0c3a0d6c1698633032a089c18e8005047e021469c41958c66005422282270816115c0ca411182221f52027c62f00b20b641178131009e016416982eb000a0a2c05582350696083a027cef1045e016431982d30c52)))) (q (q (ReplayFast.packedGroup 6 0x9e0d1813b0bae194c5548455143a1c5c38980470e7a1bc409d85d70346115405486531ed622940be8a1d0b4e149c01380bd181104460ad82e0817f1fdc48e83d7124d027e1478c1680bb1e6c7664055806600147f4805500ba015456c884f00660bac129827f04f210a415484cf0eb611b413a88b1049901567f48ad9109e00cc002852300aa094c13f85ff09ba1d6c28481ac80ab148c0588fe9109e00cc002828b0c4e015416a85cb0b8a074412e85ff1f5225344b28509042e2f2202ac6310c4e18bc0588fe900660004427893f013e0bac02a80ef0436149408283c3017e21ec4b28509130a26040cd815b02d6392c7df40bf8a4600142ff81b7048a19445da8433039e1ea4011406f8192044202ec0bf098d0156019800511ce14d40db805500ba01bc7f48c4f017f0a2c04ac627025101be00082eb018a313c0bb889680bb239c0db80050fee000470c886680ab0bac02a80b105d6313c043817704f6024c44b82ab0129015616d82a7055617fc043817704fe024c628801715b2031c110875e80670afc00281d505a60b6402a80d5034e01743c588c51142231c43388ab0ca6176413b806f029a2d4446181bd116601e40b380ab006602fc45d85c10c5e189c3188fad0d8e15ec6848af1117e11342b782ef11823404204830702c5053645088ab04ee219c00280650262008c2e18bd51f5a2f92037c27702f2067c36a88c30d7e2d4435c80650046170c14c405d80aa069c16c82d3057e0014037805d029a0bf40c2819b121e09dc3228b290c7e186436189230e46176c1e183f31222244a0c2c2bf05a60b640d3814d0ca6176409c818503872ebc398891e830b0afc16982d9034e053432985d902722ebc115873113fd053609c82e7000a24a4502819b0246056c13b82f50546190c31e8b5105c204c43688bd5030a02dc140405d82720b9c0d382d9057e0c040e18929140a2944091815b04ee128417a82a30c7a0b8436686d10cfa1a340c2814d02d602dc02e8eae83870c0416c82bf03860be417e43018346066c49242f985f2243c49281bd12250be63298139057e048c4d381510b8219e401986bd01061ccc17c8b2885fb249c3c48a0283870b6403c81670066170417e819b0386293c0918655134d0bf6492853910e508ae091827705ea2ca20e1c6530246269a037c2d905a60afc00289ef13da2424329819b024601bc4f583d10e42279424389e9026a276403c81670066278c2e0822b1f921c5c4f3873d01b217546f64135925614a41f281c280df2424091800516a201ba02ac2d905a60afc02a882313de27b445082fd13d606ac058890901421cc409a42fd87d63efc38b87150cfa1a1c48480a11119015602a82fb8fce0014433829781620c4a09ac0050262008c591405585a60b6415f8005052e211c49480b10142048c591813116a224a409188470142294c0028a511eaa195c7308f8d16de05f4240813500aa0fec523831d081229c43e44297852e211449380a10ed6056c5014297852e0ad60d0819b0fed0a5e32985d902722ebc14b81ab01621cc415a42f984ee14a44fd42b5800a247c0a381310f950a5e17d802f07860b4c17c80b107d61fdc09182b503763cec14b800e85f70b4c43982f9800a02c4492819302462c8c5008f4104ee2d9217ac27702b61e1a176c7f710d2219a174c8731211008e09180231179054e13a825b02a50b967de8e0d1d310b8e2808515068e152216fc77f1d99053e03c8349009d010e021901c81cb06740b986890d1619f433980e5029d0b1e24686f2858b17cc63141af8a1a06ba128c351080d00e601c859a8437030c063821b0be9039e00280e684430944110422f84fa389c00981b30d21011619d8047008908ae1e98fbe834b09e425181a5022a108a0ebc65303ad06b65da8be3086a08ac0d68bc88367236c7ee409b836608ba042c09b01090af6041862c8447088c10942b585920c9a133c4dd04cd07060cf8493014e070418d42af8b9a18d214fc0bb02ba0d9c07d86850de21c341d5863f0e0500e619083df00710a1617e83df078e24b2139c2690abe08747fb8e6284d3050c7f3425d818e0b120f0c1a7000207847128729067909263ad8e350cb20ad211dc50508fa0bc415a41e98c96009209fc39b027d06be0f48699035d04f6063811082132f742168d44812b025408440dd827a01e406e825c827b08ec06e8079049201a409e42498a0a050c1b1413d81ba01e4105889d0c520bac712813d039a078400280350515082e319807904161414183847d113a3b8c3ad8ebb1fd20924224879700d22b64468841c84930374124425d80d2084a105c6331fd2113a06ec0dd04ba01e42a180330415097603c8467004903763ad8517036213f403c84e504ba0c8c13480dd06a20e840af42698646041c42780dc84bb13f40d887110cb210cc2f1888f1d21092603c80f6848b0bdc0b6884f1c4908ee03c80248473048c34b416d8c8e19440b6423785aa1972119c1cd051508c62ad861a845f1e6c1224227850a1b8a03bc077013a347c1cd8d3480ef2c3c03b8287045e35841c28338842313542668f1b119508260328a3d145a28fc420802d12f501de2dd807717f20e2c5fa41df841a0002084cf4f04a210ca05ec109004e142c00186f9046613247f182f506d202f41d541438a0a050c0ef804f1de2) (q (ReplayFast.packedGroup 6 0x248417689270132027c01689210bae17bc01388e70a6a0c543a1871b10ce019403c8e17124a3efc1e190450025019604f85ef004e239c29a8867000a019c4894027813e219c01387f7034200b449080650276175c0874065924a249c01387f7013e219c36e83eb11f621cc0564027805a248404f886703aa02643ce87a101aa249c3298065124a0c040738bb1122602fc013406590ce223c4848e1700c902fe0b380128133027c1678866805b02fc484802d1226027c2f7800501c61fdc49388670a52223c47380678a9a019c04c40e3805a027c07180bf121200b4489809f10ce249c1f480b9021223ec3a188250d0219d44738c1b030603b205fc02d10ce019604f85d91226001416489270a520c5c396831503761fdc3a0872300ca23ec063825b1e7615d41ed891080cb244c04f82c900ca249449380050bb214a418a87410e461cb43fb81a90afa41dc4884065813e12c40738926805b219c493802d124a01943fb809f017e013447340bf813e00b449280650fee0fac7df87130d560ba400282d3104a2d7c79988fa805b01943fb809f0082247449380bf0ca6044c48486fb06220a9443381a1005a239c412867711f5044e433809f0bb201943fb81a10272043e04f89270ca606ac0e1406580ca385c00983c3049d019604f892710ce17bc002810f1c2e24947df87170e7a044c473806503ad044e433809f111e0ba2087c867013e1cd438d8fbf1c2e249204fc09f12520b6447380050ed9027e75587f71252044c48f809f12261734087409f822a2424433809f124e195c77d4113813e249c1f581151212219c32b81131f610456493812d022a027c49384b110ce0c0455487190ce61c5c33e812711ce01840768183040d049e04f8927125200147c288250fee23ec607857d0e261aac12581bb08d9027e4948925124e06ac04f8f8311cd027e43381ab0e62247c0938131000a0754165809f1242130c1e181350fee0ad40308137197e24746ff86710cda19f4378885702520a9209bc081158104d60ea8867000a385c000891300ce2af204fc86703560b2c398891f024e001404f8e17122606dc296806704021a840ab409f83561cc448f886702760b2c0ea8127026200143fb82b5013e018442b867f0ce637fc48e8cbf01022af2032c92905a214d4032412d813e045675587f68213039c16b8b510b86247a073c005124a0c0409a40e3924e244c15f8eb1000a2494433830105a20b2449588e7121215f441288fa815b2094484409f81aa0fa41f580bf122632fc492409d9a52027468f409b8696153204cc00115f1024e20f82190159023e0848d2280db0a3404f4059856e3fca026c27107d6195403082d1025a298200bc09902d1004e1428538801f004c00786310c5e16d413f865f002e013481e808e8027003c04986310c5e01e4026865e801f16d400981b50c6218bc1088fab0126003c03c80b11f5a01640008417043a225a02cc2d30001003e2da80131f5603dc02c811501260d7c1b183b31f5a0aa417580e304ea003a02cc5b500263eac3138059039a03da02cc00102c616d40098fab1f5a0aac0bc40138c4e004c3728fac802718bc2e581b50b6a189c0498115026e17bc19782f1013600143a881b3029a0d7c0098e99053a0164036824d035e039a0a6c093026e091c7f641378b6a06043038001026d004e13e80131c4e1c9435481b506be1464272822f0e9e15aa08ac5b50c5e141c026811504fa002c0bd41158b6a1e442e940e38b6a09fc08a801304f61d4470680930d6602c412180790371024e313862f0126172c7d686e50bea026e2da8fff002e026a049cfad0126058c15982ab055a0532049c62f012602c42da80e3099a09fc00b819881c718bc049804d0c6216d432f85d2812716d431780930ba209fc00b809b0be9024e07185b503ba032404940e38b6a031c049c1a7012501362da827b009a058c31381cd033e0acc0a6404d8b6a09fc005817b0c62141c2da81b505e2173407184bd005e0132071c6310a0e16d40da82f101c5067e2da827f002e002c13d80b10c4e1b04283830f1c7e20941a0418586a203da0c0c5431f5505e6159820c81f703ec79741638c4e10ca0a6c1df02dd007e14582a7003d04de012854301ed044613b81108267010451b4085810a04cc22d819681f7001454540eb9e52082c81340a9800a00ec40c80fb139e02a44e188ff0076206405180fb139e124c44981a1024604dc07581810e8a195c4e841379126124c3378687037d03ee449803b103206ac07d8ed711fe270c0918eef1d96120414f89cc82530c4409b8ba481f7272c4e1803b103232fc4dd83dd1126018c77784810356224c01d88191d9623fc4e6812303920574337868701f502f61b08bab0bfd02a61f089c280cb190418a405784360412025c3f30279011e011891e8077011c01d81a700ca04c475582d311fe26cc0d289ab000a1f12023c03b00ca23fc0918131129e00141ea403b834e031c01d8046807f015c0e8403b809600ec01f80fe808f019402380c71d5602a42e080bd000a3aac06381a701fe02ac03486af15b2094c11e40a99d56031c05480bd80f20004101830b00663cec12a86af04e6006a054c0cf1d56031c0d380ff15b201542b880a9000a01a46aa823908ce1d92054c571000a18bc7ff8c51050e3422023c00517b9) (ReplayFast.packedGroup 6 0x254c1e180d08033221c062801911e6260c0688b7d0902254c4ce81bf0d0a1b2476f896a803f013c005ceab0a26069c03c862f00d200140318633003e002c394809101fe0fbc02e804b012e08fc0f1401f8eb6007a031c62f1d5601e4034846680bf15f401d4049834e01ba01bc1a31d66392c0c340318142018c0724027848204843d481628033031425e40038062000c83a848103ca12544c780191016028c0138e9f0162087c01b862f112d00de002861f08f6058428e87cd0eb609fa013c40f0822009c2e680b104fe00143e64019910a029c0918019081e104420489950276009c13f89690572056c0c58aca804f221420489950276010401b870b0d06009a00cc9a10ae2029c442819b0c3e3a7c7f5821f08f625a40ac816b0d161a9400c821705be254201bc40108123e044ca4031800641d447840038902124c15d848f02ea187c42f8003034623cc1ef8aa90e2e1cf415780410c6a17041678ded0c820cc2001c56d10be068c47983df000600c4197807d006e173402485df1416005c30840498f2e286c60940378e321c8c479818d000a167a018c61f11ca00c4476840901b211ec7f5864d0bee26b2018c8e511e615b40d18799027600dc4748005006100de1f780790ada00143ad823b049223dc1ae864101ad000e47983df0cae15b442f81a309621fc404088e5000a00dc4c382a111d223842c480d3016623b409d82b10092190438a871908aa1bbc3398723062203a42cf8f630782017c7f1808b06ca000c2738305074502ce20481d9063a02ca040c7f110be12c4197806307fe020458a40df80d200d2029c4dd00a6037a071c6b70451037607884d881a3069c09e40c587e601ea05dc2c300cd02d61bd8302812307540f0404b8c5e0372020c041016a02444d14041816a268c0d58ecb016a268c4c280d112aa2694025880f07c602c42b888f5014e2d444c980050356267c05d898d0bca0fb402080c5173502ee1f1857b01760b1c31b826a809706ac02540d1816a268c0688e17101d03464d288f5130a25b41f18cc28197385c03d40c58806266205ac96d134a23d40e0898481233ac4048800501c5024600b80c501a20244065826f0a52201405a80a501dd02d60028bdd016a2dc2071c0170a9a020457b8d470122032c09182fe81a31534066c0051a8d032e444852910f1031600b8081000a2bda048c887101a018c4ba408d819201e418e8ecf0c760d6c49a810080f7005c7554023802604c4011406780ce21ec17d80331d55019e033807b05aa004203dc1b70026019c17581d50002015446288c70a560754002854f189e1f9c0bb82608047008c5f8405b9de2016c02e805b0a0a382400283ff04e6241a02dc05b000a004c06a829680e301c42ff405b80f6001469c847d00b6201c31984bd005e01c405f82e30bfd01ee0028d3900b6023403d8c2f03cd0236002900d108218cc317826280f7001402d85050ae6156c2708fe7113a34e4617802f03d602fc735834706923d84039c1d3041d016e2398079020e18bc075402d8d561b24016403f8452005e01f805b00e60244139821b002e0b6c37f8a770a1d00fe0d3801700b609cc039821b01220b543b9807b031e00fc37f407b8002054c055806480e7005c000805b034e0312005c00b020d005e00b805b04e6069c10d800b0209005e005806900b6069c16980730a46083c065801701fe00140f987c680e7016c1398073057a03e4520407380d20b6400282ad1a8d016e2fa8021801618a4317875b0a2602342338005034e007c71280ff03c2032401a8b070465007e31780051fd22b6413f828a8037007c12f400d9d56002e101800d0016000403980790036016c4578f7d05b9006e07c8020801b003403c830b1d62002c000803304ae204400d400d80023ac4169807b1d6a03d40d480791e7e05140978073001a022600287c680f7000403981a91d620b4c03d8021801635c2006c1a9103a12ba005c00d01ea03f43bd800a801b3aac03c8b370002003401988cf011218cc04b8020801b3fa4005c00b00f22cdc0af400b8eb604c40008eab0c5e0b4c116400989720cfc1ba83d911ae065a003c0071d62001c1a88eab07fd001e1a8800b1be2001c28085450a2230fc0ff830d0012135408c400b85b20d44280830d00163ebc12881e9000a181c14a8288800f034400383510a020c34006875b0cb20c240668f8f0f5e15745a8866a800f0d44280830d001a1d6c00385151f4a151427285e103f103461a8811d06a21404186800d0eb619643028796819b14047d78bc4817f11f456283b8813f00a4022408b8ae60fec2ae85b280bb1d5c2ad855104d20d14562835308fa0d443198ef1017e01741fd8259074a16cc0c880cd01a23aec05781d301c600142ff803716e62ac45a68b6d16ea2dac0f2808b013d038e56287570ab60d1423e85b301a2074c136405d817e1d5c270875b04d22b141a9814301c60174046816d0f2d038e05f875706a209b42ff8005006a18bc133828a817f0d4c0c240ad8d8214641af409f8dda3f8a04ccfa9018901f61f28aa8802300440ea800103f500460ea8001004a075400282eb046a06c4008807d05160e8409885b105ee304a03ec60302c617142e5879a80cf0754112406583a20a440e5402d82b6085c03e402783360b3c2984013813e009c4738927005a))) (q (q (ReplayFast.packedGroup 6 0xc718400f8196002c00680031c620324035400b800600aa004c00301610006000800e800f0f0c778850508fa00bc02d857306e20014057863306fd000e004800d01ee069c0018007001a0afc00b800b000a0264013400b801a001c004801706be0fbc0d381f3052202b4055832d0016109422c840902c9002e0028241000e00ec5738631011d000e0058009034e001c062800d1c4a1c24001835f01ee088c01a4003834e003407f80c30d461ca421180251c4a000c0048023000e00a4213837706ea071c016802102de081423782e4805b3c6c3188f028043069c00680ff01860094351872908460dd471280030046001c034831f05b605040108e0c8053069c062800d0e120024003835e804b3aac0d3800d004a03fc05b8e250016000c06283c3000a019c0198041130225347df871312ca00b4009402580aa019c00281f3001a01d2005c009001a07ba001c0250b9a003400380231f0a3aac00b8009034e390c1af8de30bfe00d400180290d26002a014ceab004a180c0d3800d005203fc19b80070046109a014c0091f0a069c721800d000e3aac00b835f1bc617fc0018025004603cc0b48035032900967558f850012069c721800d000e005c1af8de30bfe00d400183ef004602d40ca4009800a3aac01281f300122d1a012c0251d56005c1f781a70046003407f8e25018607b444b4025805200940048eaa804b009404d8031006e1bec0798087034e001c08b8e230896113c24c841c806300942a683ef0136021c6588333005203cc72380310df600de16d803d045100c609881a70046001c0498011000a052a014c0250a9a0cbc65881a70046001c00680d50e5203fc712846300a2109c0028caf1a462bdc0c48c4a804b0034755800900d1008e00f8eaa801f007c012400b90ca2f72003c007001a07bc0068007006e002c0078023005200e464982c50062000c2c98c4a8073001c066800d000e00dc005800f004600a401c822901ba010c0364039801a00c406f80030b262972014cdd31636375c0718c9503ea0a4c06f8c148047003c01b83450016001c00680d50046374c58d8db1192a0a0c01481b70089008e01b800f000e002c1a28023045200c400680d505e607bc00181db000a351c696809f1895008e00682bf03ee008a007c727001e022201bc017000e003407b403180f201a2011c61104260102010c2050b7e109a00dc10307fd002630384ff0536002405880208013003c00485c902620222004c02307de025429d80950c0e3eac3188007003e0bac01982d30012001400d40098c62001c041860709fe003c00f80310d461ca407f871d0186014c3328409001100c60558ad903e603cc22380370486046c0184037829210240428031800a01da011c083003e0bac02b4021803e35c200cc9330042214c05080050262033c00c40218042008c70b89330022299c24988d50336008c01d8229006e298c0188a57007215fc06084b50e261bc41d683110df627cc0678668806f2354499819b007604ec01b8a691f0a0b5400180cf13e605447a5868e806f235409d89330022299c24980cf01c100c61f7808c804700fc010c8d50b6e0b3c0018f8514d1007e01b8031005600dc00f802108fa14140188015008e008c0178513158a08c405f82c11bea0d1c0a78072808f18cc25e8031006f3bc400b81e707fe00aa011cef10042008c1ff803180ba007a011c02b08ce008c00f850500420f0c719802f00e2042a011c02103cd007610d8c888023004400e8033004500760188a3f003a02ec4f2401d803a283c309801080630b3c033401d865e007403d8840803b019c01880a9147a00740d5801101723e0c51f4031803a06ac51e8011104a3e0c4f28a3f0e5a019a00eca3d065e001451d83e5023e28ec03381a3147a0044002803b1f0a15f44958a3e80230004008800500390046018897b00ce01844208791002100c601883c3006e14bc0248038806f00c41e18a3d147e25ec0008067006e012c1044037838a21041f488690266283a018c067000200c40028d390a4225ec0628841041201841f6854d15f100c651e852112f628ec51f800500ce01340d189b500be210200ec04702622af200dc01b1c8e007200dc75d027e027200cc0b11645000e47980031322006c4d08491110e049400c880d034225ac002880902b600dc279817101ca1dac31b810d0d0a036c4b082d50bc603ea013c2291896007c22e4003804e00644068983014a001400180b116e5009e01885cd004e268400c880d090212644c1810b11e626740ae8005042a1f0c4b586370da208dc02740318062221a027c11112c100c6020802713420064406810b07621c5c33e847f006225d464688a88063009c00c810b008226844398961101a0ec438986f1130600c44cb8f2d0df6226c4ce831113160d9c1d4403188fe006401389a102160434646817c804f23cc00dc019101a202400281ab033a1cc44c18991000604ac0b9868b0ce6009c4ba801b110d009e00c880d098632fc1e18f151315006e0928030803323cc4438123003225ac00d8953042e009a025c1a7000201ec0058056804f00140d380011d56026401a8bc88037001406380011d56389401a884f0d5e06ec17b8065004e006a00cc887003226840d1899111e612444b58a29006e056c34286870c6e1b2438a8efd096a) (ReplayFast.packedGroup 3 0x64400540078006001c23e805d002a016c3198596801f00040048003003e17341664009800a000c007863300ba0024317823e8013003c004802716e1003e69c8007002a003c31981f0801f34e4007801500262dc401184910c663512007c01900220f7c1f1800e800700140018264800f000c003401b8006006a005c00b00b1009e0018146804b002c03f40238006064a010c003005d00760058658802f000c7aa4015800602c2007c00310a1003600183fa80170054001c0211d560034065800b03fa007c001801c801b005c001800d1c92069c007815500a207ea00bceab002e000c0068e49017a003a010c0c9001a)) (q (ReplayFast.packedGroup 1 0x50c2b9855d113a00340008003003e006c42c83c0800f0024003800f000618cc22784450a261d6c002801f1a72005c01088fd09fa007471a8227004a) (ReplayFast.packedGroup 0 0x140008583002a2dc2000cd491de218bc00f800702fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23140 : (runProg 6 (evenMask 217) (s23140,get4 s23140 0) p23140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h82 h86 h88 h90 h94 h96 h102 h108 h120 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z996,(R (R Z5676 u93 93) u102 102),Z996,Z996⟩,⟨Z2083,Z7148,Z2083,Z2083⟩,Z3099⟩,⟨⟨(R Z192 u76 76),(R Z4931 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1290 26),(R Z6184 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2348,(R Z7264 u82 82),Z2348,Z2348⟩,Z3437⟩,⟨⟨Z401,(R Z5097 u78 78),Z401,Z401⟩,⟨Z1734,Z6817,Z1734,Z1734⟩,⟨(R u113 Z2570 113),(R Z7491 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3706⟩,⟨⟨(R u15 Z732 15),(R Z5281 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1927,Z6975,Z1927,Z1927⟩,⟨(R u127 Z2846 127),(R (R Z7736 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4051 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u93 93),Z5770,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2141,(R (R Z7174 u82 82) u88 88),Z2141,Z2141⟩,(R u127 Z3162 127)⟩,⟨⟨(R u22 Z261 22),(R (R Z4982 u76 76) u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1363,(R (R Z6677 u44 44) u108 108),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7293 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3512⟩,⟨⟨(R u26 Z469 26),(R (R Z5159 u78 78) u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1798,Z6886,Z1798,Z1798⟩,⟨(R u113 Z2636 113),(R Z7524 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩,⟨⟨(R u15 Z763 15),(R Z5307 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1944,Z7019,Z1944,Z1944⟩,⟨Z2883,Z7766,Z2883,Z2883⟩,(R (R Z4155 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4869 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5802 u102 102),Z1129,Z1129⟩,⟨Z2181,(R (R Z7202 u82 82) u88 88),Z2181,Z2181⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5024 u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1396 26),(R (R Z6743 u44 44) u108 108),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2504 u128 128),(R (R Z7389 u44 44) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),(R Z5185 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1834,(R Z6914 u82 82),Z1834,Z1834⟩,⟨Z2689,(R Z7551 u88 88),Z2689,Z2689⟩,Z3862⟩,⟨⟨Z941,Z5471,Z941,Z941⟩,⟨Z2029,(R Z7050 u82 82),Z2029,Z2029⟩,⟨Z2965,(R (R Z7823 u44 44) u108 108),Z2965,Z2965⟩,Z4454⟩⟩,⟨⟨⟨Z158,(R (R Z4906 u76 76) u78 78),Z158,Z158⟩,⟨(R u22 Z1185 22),(R Z5835 u120 120),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2237 u108 108),(R Z7231 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨Z369,(R Z5058 u78 78),Z369,Z369⟩,⟨(R Z1470 u30 30),Z6776,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2536 113),Z7432,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨(R u79 Z657 79),(R Z5244 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1869 u108 108),Z6944,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2738 113),Z7610,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3998⟩,⟨⟨Z976,Z5615,Z976,Z976⟩,⟨Z2045,(R Z7092 u88 88),Z2045,Z2045⟩,(R u127 Z3050 127),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R (R Z5702 u93 93) u120 120),Z1016,Z1016⟩,⟨Z2110,Z7156,Z2110,Z2110⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u1 Z201 1),(R Z4935 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1297 26),(R (R Z6332 u44 44) u108 108),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2353,(R Z7275 u82 82),Z2353,Z2353⟩,Z3454⟩,⟨⟨(R u1 Z415 1),(R (R Z5118 u78 78) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1759 u102 102),Z6841,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2593 u82 82),(R Z7499 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3722⟩,⟨⟨(R u79 Z743 79),Z5288,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1931,Z6994,Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z7744,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4074 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4835 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1082 22),Z5784,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2146,(R Z7185 u82 82),Z2146,Z2146⟩,(R u126 (R u94 Z3212 94) 126)⟩,⟨⟨Z269,(R (R Z4992 u76 76) u93 93),Z269,Z269⟩,⟨Z1370,Z6700,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7310 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3534⟩,⟨⟨(R u26 Z476 26),(R (R Z5163 u78 78) u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1814,Z6898,Z1814,Z1814⟩,⟨Z2664,(R Z7529 u88 88),Z2664,Z2664⟩,Z3799⟩,⟨⟨(R u79 Z793 79),(R Z5434 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1999,(R (R Z7029 u44 44) u108 108),Z1999,Z1999⟩,⟨(R u49 Z2926 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4206 u93 93)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1153,(R Z5807 u102 102),Z1153,Z1153⟩,⟨(R Z2185 u108 108),(R (R Z7208 u82 82) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z335 79),(R Z5029 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,(R (R Z6750 u82 82) u88 88),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z7401 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R Z562 u76 76),(R Z5210 u93 93),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1848,Z6929,Z1848,Z1848⟩,⟨(R Z2696 u120 120),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3875⟩,⟨⟨Z951,(R Z5479 u102 102),Z951,Z951⟩,⟨Z2033,(R Z7068 u88 88),Z2033,Z2033⟩,⟨(R u126 Z2997 126),(R (R Z7834 u44 44) u108 108),(R u126 Z2997 126),(R u126 Z2997 126)⟩,(R (R Z4502 u93 93) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z4914 u76 76) u78 78),Z164,Z164⟩,⟨Z1192,(R Z5850 u120 120),Z1192,Z1192⟩,⟨Z2300,(R Z7248 u82 82),Z2300,Z2300⟩,Z3359⟩,⟨⟨Z376,(R Z5065 u78 78),Z376,Z376⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6786,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z7452,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3651⟩,⟨⟨Z689,(R Z5254 u93 93),Z689,Z689⟩,⟨Z1885,(R Z6949 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4018⟩,⟨⟨Z980,(R Z5620 u102 102),Z980,Z980⟩,⟨Z2049,Z7098,Z2049,Z2049⟩,(R u127 Z3062 127),(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1021 u88 88),(R Z5757 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2116,(R (R Z7163 u44 44) u108 108),Z2116,Z2116⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z4957 u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1304 26),(R (R Z6552 u44 44) u108 108),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2361,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2361,Z2361⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5135 u78 78) u93 93) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,(R (R Z6851 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R Z7504 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R Z5295 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1935,Z7007,Z1935,Z1935⟩,⟨Z2871,Z7751,Z2871,Z2871⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4846 u93 93) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1089 22),(R Z5792 u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2156,(R Z7192 u82 82),Z2156,Z2156⟩,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z5000 u76 76) u93 93),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1377,(R Z6717 u88 88),Z1377,Z1377⟩,⟨Z2454,(R Z7317 u88 88),Z2454,Z2454⟩,Z3545⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5174 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1819,(R (R Z6903 u82 82) u88 88),Z1819,Z1819⟩,⟨Z2670,(R Z7539 u88 88),Z2670,Z2670⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5441,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,Z7036,Z2006,Z2006⟩,⟨(R u113 Z2943 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R Z5812 u102 102),Z1171,Z1171⟩,⟨Z2189,(R (R Z7213 u82 82) u88 88),Z2189,Z2189⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u79 Z344 79),(R Z5037 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,(R Z6755 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z7407 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595⟩,⟨⟨(R Z588 u44 44),Z5218,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1856,Z6934,Z1856,Z1856⟩,⟨Z2700,(R Z7564 u88 88),Z2700,Z2700⟩,Z3886⟩,⟨⟨Z967,(R Z5491 u120 120),Z967,Z967⟩,⟨Z2037,Z7080,Z2037,Z2037⟩,⟨(R u126 Z3008 126),(R (R Z7844 u44 44) u108 108),(R u126 Z3008 126),(R u126 Z3008 126)⟩,(R Z4638 u120 120)⟩⟩,⟨⟨⟨Z174,(R (R Z4919 u76 76) u78 78),Z174,Z174⟩,⟨Z1201,(R Z5869 u120 120),Z1201,Z1201⟩,⟨Z2327,(R Z7253 u82 82),Z2327,Z2327⟩,Z3394⟩,⟨⟨Z380,(R Z5069 u78 78),Z380,Z380⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6793 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z7469 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3680⟩,⟨⟨(R Z695 u30 30),Z5270,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1913,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1913,Z1913⟩,⟨(R u22 Z2769 22),Z7630,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z4032⟩,⟨⟨Z984,Z5628,Z984,Z984⟩,⟨Z2065,(R (R Z7113 u44 44) u108 108),Z2065,Z2065⟩,Z3073,(R Z4751 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,Z5764,Z1065,Z1065⟩,⟨Z2133,Z7168,Z2133,Z2133⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z4963 u76 76) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z6656 u44 44) u108 108),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u126 Z2380 126),(R Z7288 u82 82),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩,⟨⟨(R u65 Z449 65),(R (R Z5154 u78 78) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1788,(R (R Z6875 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R Z7509 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨Z1940,Z7014,Z1940,Z1940⟩,⟨Z2878,(R (R Z7761 u44 44) u108 108),Z2878,Z2878⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z5797 u102 102),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2170,(R Z7198 u82 82),Z2170,Z2170⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z308 15),(R Z5019 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u95 95),Z6730,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2478,Z7340,Z2478,Z2478⟩,Z3564⟩,⟨⟨(R u15 Z518 15),(R Z5179 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1825,(R Z6908 u82 82),Z1825,Z1825⟩,⟨Z2682,(R (R (R Z7547 u44 44) u88 88) u108 108),Z2682,Z2682⟩,Z3858⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R Z5452 u93 93),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z2024,(R Z7043 u82 82),Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4898 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5823,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2230,(R Z7218 u82 82),Z2230,Z2230⟩,Z3317⟩,⟨⟨Z359,(R (R Z5048 u76 76) u120 120),Z359,Z359⟩,⟨(R u96 Z1438 96),(R Z6762 u82 82),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2532 113),Z7419,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3632⟩,⟨⟨Z618,Z5237,Z618,Z618⟩,⟨(R Z1865 u108 108),Z6939,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2727 113),Z7595,(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R Z3980 u78 78)⟩,⟨⟨Z972,(R Z5608 u102 102),Z972,Z972⟩,⟨Z2041,(R Z7085 u88 88),Z2041,Z2041⟩,⟨(R u63 Z3025 63),Z7850,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4722 u120 120)⟩⟩,⟨⟨⟨Z186,(R Z4927 u76 76),Z186,Z186⟩,⟨(R (R Z1282 u90 90) u93 93),Z6028,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2343,(R Z7258 u82 82),Z2343,Z2343⟩,Z3432⟩,⟨⟨Z392,(R (R Z5090 u78 78) u93 93),Z392,Z392⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6803 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z7481 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3697⟩,⟨⟨(R u15 Z727 15),(R Z5277 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1922 u102 102),(R Z6958 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),Z7671,(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z4040 u120 120)⟩,⟨⟨Z988,(R Z5650 u120 120),Z988,Z988⟩,⟨(R (R Z2079 u102 102) u120 120),Z7133,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R Z3094 u44 44),(R Z4761 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4771,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1004,(R (R (R Z5677 u93 93) u102 102) u120 120),Z1004,Z1004⟩,⟨Z2084,Z7150,Z2084,Z2084⟩,Z3101⟩,⟨⟨(R Z193 u76 76),(R Z4932 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1291 26),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2349,(R Z7268 u82 82),Z2349,Z2349⟩,Z3439⟩,⟨⟨(R Z403 u88 88),(R Z5098 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1735,(R (R Z6824 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2572 113),(R Z7494 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3713⟩,⟨⟨(R u15 Z735 15),(R (R Z5282 u102 102) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1928,(R (R Z6977 u44 44) u108 108),Z1928,Z1928⟩,⟨(R u127 Z2847 127),Z7738,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4829 u102 102),Z35,Z35⟩,⟨(R u22 Z1077 22),(R Z5771 u120 120),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2143,(R Z7176 u82 82),Z2143,Z2143⟩,(R u127 Z3164 127)⟩,⟨⟨Z262,(R Z4984 u76 76),Z262,Z262⟩,⟨Z1364,(R (R Z6680 u44 44) u108 108),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7305,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3530⟩,⟨⟨(R u26 Z471 26),(R (R Z5160 u78 78) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1799,(R Z6887 u88 88),Z1799,Z1799⟩,⟨Z2647,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2647,Z2647⟩,Z3773⟩,⟨⟨(R u15 Z765 15),Z5308,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1947,Z7020,Z1947,Z1947⟩,⟨Z2884,Z7768,Z2884,Z2884⟩,(R (R Z4156 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4872 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,(R Z5803 u102 102),Z1130,Z1130⟩,⟨Z2182,(R (R Z7203 u82 82) u88 88),Z2182,Z2182⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5025 u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1397 26),Z6747,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7390 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3577⟩,⟨⟨(R u79 Z555 79),(R (R Z5187 u78 78) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1837,(R Z6915 u82 82),Z1837,Z1837⟩,⟨Z2693,(R Z7556 u88 88),Z2693,Z2693⟩,Z3863⟩,⟨⟨Z948,(R Z5474 u102 102),Z948,Z948⟩,⟨Z2030,(R Z7051 u82 82),Z2030,Z2030⟩,⟨(R u26 Z2981 26),(R (R Z7824 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z4908 u76 76) u78 78),Z159,Z159⟩,⟨(R u22 Z1186 22),(R Z5840 u120 120),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2238 u108 108),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨Z372,(R Z5060 u78 78),Z372,Z372⟩,⟨(R Z1471 u30 30),Z6777,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2537 113),Z7446,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨(R u79 Z659 79),Z5245,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1870 u108 108),Z6945,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2739 113),Z7616,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z4000⟩,⟨⟨Z977,(R Z5617 u102 102),Z977,Z977⟩,⟨Z2046,(R Z7093 u88 88),Z2046,Z2046⟩,(R u127 Z3051 127),(R (R Z4739 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5705 u93 93) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2112,Z7157,Z2112,Z2112⟩,(R Z3119 u128 128)⟩,⟨⟨(R u1 Z213 1),(R Z4953 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1298 26),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2355,(R Z7276 u82 82),Z2355,Z2355⟩,Z3455⟩,⟨⟨(R u1 Z426 1),(R Z5120 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1760 u102 102),(R (R Z6843 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2597 49),(R Z7500 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3724⟩,⟨⟨(R u79 Z744 79),(R Z5289 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1932,(R (R Z6996 u44 44) u108 108),Z1932,Z1932⟩,⟨(R Z2855 u120 120),Z7746,(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1083 22),(R Z5786 u120 120),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2153,(R Z7186 u82 82),Z2153,Z2153⟩,(R u126 (R u94 Z3213 94) 126)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4993 u76 76) u93 93) u102 102),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1371,Z6713,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7311 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3536⟩,⟨⟨(R u26 Z478 26),(R Z5168 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1815,Z6899,Z1815,Z1815⟩,⟨Z2665,(R Z7530 u88 88),Z2665,Z2665⟩,Z3800⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5436,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2001,Z7032,Z2001,Z2001⟩,⟨(R u49 Z2929 49),Z7778,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z5808 u102 102) u120 120),Z1154,Z1154⟩,⟨(R Z2186 u108 108),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z340 79),(R Z5032 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1408 26),(R Z6751 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2525 113),(R Z7402 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3591⟩,⟨⟨Z579,Z5212,Z579,Z579⟩,⟨Z1850,Z6930,Z1850,Z1850⟩,⟨Z2697,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2697,Z2697⟩,Z3881⟩,⟨⟨Z964,Z5481,Z964,Z964⟩,⟨Z2034,Z7069,Z2034,Z2034⟩,⟨(R u126 Z3002 126),(R (R Z7836 u44 44) u108 108),(R u126 Z3002 126),(R u126 Z3002 126)⟩,(R Z4506 u93 93)⟩⟩,⟨⟨⟨Z165,(R (R Z4916 u76 76) u78 78),Z165,Z165⟩,⟨(R u22 Z1194 22),Z5853,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2301,(R Z7249 u82 82),Z2301,Z2301⟩,Z3380⟩,⟨⟨Z377,(R Z5066 u78 78),Z377,Z377⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z6788 u44 44) u108 108),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2543 49),Z7454,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3661⟩,⟨⟨(R Z692 u30 30),(R (R Z5255 u93 93) u120 120),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1887,(R Z6950 u88 88),Z1887,Z1887⟩,⟨Z2750,(R (R Z7625 u44 44) u108 108),Z2750,Z2750⟩,Z4020⟩,⟨⟨Z981,(R Z5621 u102 102),Z981,Z981⟩,⟨Z2050,Z7100,Z2050,Z2050⟩,(R u127 Z3063 127),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4801 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5758 u102 102) u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2125,(R (R Z7164 u44 44) u108 108),Z2125,Z2125⟩,Z3124⟩,⟨⟨(R u65 Z227 65),(R Z4959 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1308 26),(R (R Z6584 u44 44) u108 108),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2363,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2363,Z2363⟩,Z3462⟩,⟨⟨(R u65 Z441 65),(R (R Z5148 u78 78) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1770,Z6853,Z1770,Z1770⟩,⟨(R u113 Z2622 113),(R Z7505 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3758⟩,⟨⟨(R u79 Z751 79),Z5296,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1936,Z7009,Z1936,Z1936⟩,⟨Z2872,(R (R Z7754 u44 44) u108 108),Z2872,Z2872⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4859 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1092 22),(R (R Z5793 u102 102) u120 120),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z2157 u44 44),(R Z7193 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z5012 u76 76) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1382,Z6718,Z1382,Z1382⟩,⟨(R Z2475 u44 44),(R Z7318 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3550⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5175 u78 78) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1821,(R Z6904 u82 82),Z1821,Z1821⟩,⟨Z2671,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2671,Z2671⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5447 u93 93),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,(R Z7038 u82 82),Z2009,Z2009⟩,⟨(R u113 Z2946 113),Z7796,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4886 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R Z5814 u102 102) u120 120),Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R (R Z7214 u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),(R Z5038 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1425 96),(R Z6757 u82 82),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2529 113),(R Z7408 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3596⟩,⟨⟨(R Z589 u44 44),(R Z5219 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1857,Z6936,Z1857,Z1857⟩,⟨(R u49 Z2706 49),(R Z7565 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z3974 u76 76)⟩,⟨⟨Z969,(R Z5503 u120 120),Z969,Z969⟩,⟨Z2038,Z7081,Z2038,Z2038⟩,⟨(R Z3015 u90 90),(R (R Z7846 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4642⟩⟩,⟨⟨⟨Z179,(R Z4922 u76 76),Z179,Z179⟩,⟨(R Z1207 u32 32),(R (R Z5934 u44 44) u108 108),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2328,(R Z7254 u82 82),Z2328,Z2328⟩,Z3395⟩,⟨⟨Z383,(R (R Z5070 u78 78) u120 120),Z383,Z383⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6794 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z7471,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3682⟩,⟨⟨(R Z696 u30 30),Z5273,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1918 u102 102),(R Z6955 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7631,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z4034⟩,⟨⟨Z985,(R Z5635 u120 120),Z985,Z985⟩,⟨Z2074,Z7116,Z2074,Z2074⟩,Z3086,(R Z4753 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5765 u120 120),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2134,Z7170,Z2134,Z2134⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨(R u65 Z238 65),(R Z4964 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u26 Z1314 26) u30 30),Z6660,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u126 Z2386 126),(R Z7290 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R u65 Z450 65),(R Z5155 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1789,(R (R Z6876 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2633 113),(R Z7510 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩,⟨⟨(R u15 Z759 15),Z5303,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,Z7016,Z1941,Z1941⟩,⟨Z2880,(R (R Z7762 u44 44) u108 108),Z2880,Z2880⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4865 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5798 u102 102),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2172,(R Z7199 u82 82),Z2172,Z2172⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5021 u76 76) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1392 u95 95),(R Z6731 u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2479 u44 44),Z7359,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3566⟩,⟨⟨(R u15 Z519 15),(R (R Z5180 u78 78) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1828,(R Z6910 u82 82),Z1828,Z1828⟩,⟨Z2683,(R Z7548 u88 88),Z2683,Z2683⟩,Z3859⟩,⟨⟨Z917,Z5466,Z917,Z917⟩,⟨Z2025,(R Z7044 u82 82),Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R (R Z7809 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4899,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5824,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2231,(R Z7220 u82 82),Z2231,Z2231⟩,Z3318⟩,⟨⟨Z360,(R (R Z5051 u76 76) u120 120),Z360,Z360⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6763 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2533 113),Z7421,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3633⟩,⟨⟨(R u15 Z621 15),(R Z5238 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1866 u108 108),(R (R Z6941 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2731 113),Z7596,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3982⟩,⟨⟨Z973,Z5609,Z973,Z973⟩,⟨Z2042,(R Z7088 u88 88),Z2042,Z2042⟩,⟨(R u63 Z3037 63),Z7851,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4928 u76 76) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1283 u90 90) u93 93),(R (R Z6084 u44 44) u108 108),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨Z2344,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2344,Z2344⟩,Z3433⟩,⟨⟨Z394,(R (R Z5093 u78 78) u102 102),Z394,Z394⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6804 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z7486,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3699⟩,⟨⟨(R u15 Z728 15),(R Z5278 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,Z6967,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R Z7680 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4042⟩,⟨⟨Z989,(R (R Z5663 u93 93) u102 102),Z989,Z989⟩,⟨(R (R Z2080 u102 102) u120 120),Z7135,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R Z3095 u44 44),(R Z4764 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5678 u93 93) u102 102),Z1005,Z1005⟩,⟨Z2086,(R (R Z7153 u44 44) u108 108),Z2086,Z2086⟩,Z3106⟩,⟨⟨Z194,(R Z4933 u76 76),Z194,Z194⟩,⟨(R u26 Z1292 26),(R Z6232 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2350,(R Z7270 u82 82),Z2350,Z2350⟩,Z3451⟩,⟨⟨(R Z404 u88 88),(R (R Z5099 u78 78) u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1736,Z6826,Z1736,Z1736⟩,⟨(R u113 Z2573 113),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3716⟩,⟨⟨(R u15 Z741 15),(R Z5283 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1929,Z6980,Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z7741,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1079 22),Z5772,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2144,(R Z7178 u82 82),Z2144,Z2144⟩,(R u126 Z3208 126)⟩,⟨⟨(R u22 Z263 22),(R (R Z4988 u76 76) u120 120),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1366,(R (R Z6684 u44 44) u108 108),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7307 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3531⟩,⟨⟨Z472,(R (R Z5161 u78 78) u102 102),Z472,Z472⟩,⟨Z1812,Z6889,Z1812,Z1812⟩,⟨Z2652,(R Z7527 u88 88),Z2652,Z2652⟩,Z3793⟩,⟨⟨(R u15 Z767 15),(R Z5310 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R (R Z7027 u44 44) u108 108),Z1977,Z1977⟩,⟨Z2885,Z7769,Z2885,Z2885⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4873 u102 102) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R (R Z5804 u102 102) u120 120),Z1135,Z1135⟩,⟨(R Z2183 u108 108),(R (R Z7205 u82 82) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1398 26),(R Z6748 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2511 49),Z7395,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3578⟩,⟨⟨(R u79 Z556 79),(R Z5188 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1845,(R Z6916 u82 82),Z1845,Z1845⟩,⟨(R Z2694 u120 120),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3866⟩,⟨⟨Z949,(R Z5477 u102 102),Z949,Z949⟩,⟨Z2031,(R Z7052 u82 82),Z2031,Z2031⟩,⟨(R u126 Z2992 126),(R (R Z7825 u44 44) u108 108),(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z4462⟩⟩,⟨⟨⟨Z160,(R (R (R Z4909 u76 76) u78 78) u93 93),Z160,Z160⟩,⟨Z1188,Z5843,Z1188,Z1188⟩,⟨(R Z2240 u108 108),(R Z7235 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3352⟩,⟨⟨Z374,(R Z5063 u78 78),Z374,Z374⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6779 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z7450,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3644⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z5249 u93 93) u102 102),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z1871,(R Z6946 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z7617,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4002 u93 93)⟩,⟨⟨Z978,(R Z5618 u102 102),Z978,Z978⟩,⟨Z2047,(R Z7094 u88 88),Z2047,Z2047⟩,(R u127 Z3056 127),(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4781 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5753 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2113,(R (R Z7158 u44 44) u108 108),Z2113,Z2113⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z4954 u76 76) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1302 26),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2357,(R Z7277 u82 82),Z2357,Z2357⟩,Z3456⟩,⟨⟨(R u65 Z434 65),(R (R Z5124 u78 78) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1761 u102 102),Z6845,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2598 49),(R Z7502 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3733⟩,⟨⟨(R u79 Z746 79),Z5290,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z6997,Z1933,Z1933⟩,⟨Z2866,(R (R Z7749 u44 44) u108 108),Z2866,Z2866⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4839 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),(R Z5789 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2154,(R (R Z7188 u82 82) u88 88),Z2154,Z2154⟩,(R u126 Z3220 126)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4995 u76 76) u93 93),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1375,(R Z6714 u82 82),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7313 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3540⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5169 u78 78) u120 120),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1817,(R Z6901 u82 82),Z1817,Z1817⟩,⟨Z2666,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2666,Z2666⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5439,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,Z7033,Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z7779,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4880 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z5809 u102 102),Z1167,Z1167⟩,⟨Z2187,(R (R Z7211 u82 82) u88 88),Z2187,Z2187⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5033 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1409 26),(R Z6752 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2526 113),(R Z7404 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3593⟩,⟨⟨Z586,(R Z5213 u102 102),Z586,Z586⟩,⟨Z1851,(R Z6932 u88 88),Z1851,Z1851⟩,⟨(R Z2698 u120 120),(R Z7562 u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3882⟩,⟨⟨Z965,Z5489,Z965,Z965⟩,⟨Z2035,Z7070,Z2035,Z2035⟩,⟨(R u126 Z3003 126),Z7837,(R u126 Z3003 126),(R u126 Z3003 126)⟩,(R (R Z4612 u102 102) u120 120)⟩⟩,⟨⟨⟨Z167,(R (R Z4917 u76 76) u78 78),Z167,Z167⟩,⟨(R u22 Z1195 22),(R Z5854 u120 120),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2319,(R Z7250 u82 82),Z2319,Z2319⟩,Z3392⟩,⟨⟨Z378,(R Z5067 u78 78),Z378,Z378⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6790,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2544 49),Z7459,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3663⟩,⟨⟨Z693,(R Z5256 u93 93),Z693,Z693⟩,⟨Z1894,(R Z6951 u88 88),Z1894,Z1894⟩,⟨Z2753,(R (R Z7626 u44 44) u108 108),Z2753,Z2753⟩,Z4024⟩,⟨⟨Z982,(R (R Z5622 u102 102) u120 120),Z982,Z982⟩,⟨Z2061,(R (R Z7102 u44 44) u108 108),Z2061,Z2061⟩,Z3068,(R (R Z4748 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5759 u102 102),Z1023,Z1023⟩,⟨Z2130,(R (R Z7165 u44 44) u108 108),Z2130,Z2130⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z232 65),(R Z4961 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R Z6612 u44 44) u108 108),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2366,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2366,Z2366⟩,Z3463⟩,⟨⟨(R u65 Z446 65),(R Z5149 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1771,(R (R Z6864 u44 44) u108 108),Z1771,Z1771⟩,⟨(R u113 Z2623 113),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3759⟩,⟨⟨(R u79 Z755 79),Z5299,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1937,(R (R Z7011 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2875,(R (R Z7759 u44 44) u108 108),Z2875,Z2875⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1095 22),(R Z5794 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2168,(R Z7195 u82 82),Z2168,Z2168⟩,(R (R u126 Z3224 126) u128 128)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z5014 u76 76),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R Z1388 u95 95),Z6724,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2476 u44 44),(R Z7319 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3551⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5176 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1822,(R Z6905 u82 82),Z1822,Z1822⟩,⟨Z2673,(R Z7542 u88 88),Z2673,Z2673⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5450 u93 93),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R Z7039 u82 82) u88 88),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4322 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4894,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5819,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),(R Z7215 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3270 63)⟩,⟨⟨Z353,(R (R Z5039 u76 76) u120 120),Z353,Z353⟩,⟨(R u96 Z1427 96),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2530 113),(R Z7409 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩,⟨⟨(R Z590 u44 44),Z5220,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1860,Z6937,Z1860,Z1860⟩,⟨(R u49 Z2717 49),(R Z7566 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,(R Z3976 u76 76)⟩,⟨⟨Z970,Z5504,Z970,Z970⟩,⟨Z2039,(R Z7082 u88 88),Z2039,Z2039⟩,⟨Z3018,(R (R Z7847 u44 44) u108 108),Z3018,Z3018⟩,(R Z4710 u120 120)⟩⟩,⟨⟨⟨Z180,(R Z4924 u76 76),Z180,Z180⟩,⟨Z1235,Z6008,Z1235,Z1235⟩,⟨Z2339,(R Z7255 u82 82),Z2339,Z2339⟩,Z3397⟩,⟨⟨Z386,(R Z5071 u78 78),Z386,Z386⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6799 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z7472,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3684⟩,⟨⟨(R Z697 u30 30),(R Z5274 u120 120),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1919 u102 102),(R Z6956 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z7645,Z2806,Z2806⟩,Z4036⟩,⟨⟨Z986,(R Z5647 u120 120),Z986,Z986⟩,⟨(R (R Z2077 u102 102) u120 120),Z7129,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,(R Z3092 u44 44),(R Z4755 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4810 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1071 u86 86) u93 93),Z5766,(R (R Z1071 u86 86) u93 93),(R (R Z1071 u86 86) u93 93)⟩,⟨Z2135,Z7171,Z2135,Z2135⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4979 u76 76) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z6672,Z1341,Z1341⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7291 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3508⟩,⟨⟨(R u65 Z452 65),(R (R Z5157 u78 78) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1796,(R (R Z6877 u44 44) u108 108),Z1796,Z1796⟩,⟨(R u113 Z2634 113),(R Z7511 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩,⟨⟨(R u15 Z760 15),(R Z5304 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R (R Z7017 u44 44) u108 108),Z1942,Z1942⟩,⟨Z2881,Z7763,Z2881,Z2881⟩,(R (R Z4153 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z5799 u102 102) u120 120),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2179,(R Z7200 u82 82),Z2179,Z2179⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z5022 u76 76) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1393 u95 95),(R Z6734 u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7360,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3572⟩,⟨⟨(R u15 Z531 15),(R Z5183 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1830,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1830,Z1830⟩,⟨Z2687,(R Z7549 u88 88),Z2687,Z2687⟩,Z3860⟩,⟨⟨Z922,Z5469,Z922,Z922⟩,⟨Z2027,(R Z7046 u82 82),Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4438⟩⟩,⟨⟨⟨Z141,(R Z4901 u120 120),Z141,Z141⟩,⟨(R Z1181 u95 95),(R Z5832 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2235,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2235,Z2235⟩,Z3320⟩,⟨⟨Z365,(R Z5052 u76 76),Z365,Z365⟩,⟨Z1467,Z6766,Z1467,Z1467⟩,⟨(R u113 Z2534 113),Z7427,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3637⟩,⟨⟨(R u15 Z622 15),Z5240,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1867,Z6942,Z1867,Z1867⟩,⟨(R u113 Z2732 113),Z7603,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3984⟩,⟨⟨Z974,Z5613,Z974,Z974⟩,⟨Z2043,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2043,Z2043⟩,(R u127 Z3045 127),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4929 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1285 u90 90),(R Z6104 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,(R Z7262 u82 82),Z2345,Z2345⟩,Z3434⟩,⟨⟨Z397,(R Z5094 u78 78),Z397,Z397⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6805 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z7488,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3703⟩,⟨⟨(R u15 Z729 15),(R Z5279 u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1925,Z6969,Z1925,Z1925⟩,⟨(R u63 Z2815 63),(R (R Z7681 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4044⟩,⟨⟨Z990,(R Z5665 u93 93),Z990,Z990⟩,⟨(R Z2081 u120 120),Z7136,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3096 u44 44),(R (R Z4765 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4775 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z5690 u93 93) u120 120),Z1006,Z1006⟩,⟨Z2108,Z7155,Z2108,Z2108⟩,Z3112⟩,⟨⟨(R u1 Z200 1),(R (R Z4934 u76 76) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1296 26),(R (R Z6276 u44 44) u108 108),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2352,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2352,Z2352⟩,Z3452⟩,⟨⟨(R Z405 u88 88),(R Z5100 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1753,Z6839,Z1753,Z1753⟩,⟨(R u113 Z2575 113),(R Z7498 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),Z5285,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1930,Z6993,Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R (R Z7743 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4834,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1080 22),(R Z5783 u120 120),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2145,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2145,Z2145⟩,(R u126 (R u94 Z3210 94) 126)⟩,⟨⟨(R u22 Z267 22),(R Z4989 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1369,(R (R Z6688 u44 44) u108 108),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7308 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3533⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5162 u78 78) u102 102) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1813,(R (R Z6896 u44 44) u108 108),Z1813,Z1813⟩,⟨Z2658,(R Z7528 u88 88),Z2658,Z2658⟩,Z3794⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5433,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1978,(R (R Z7028 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z7776,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4874 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1151,(R Z5805 u102 102),Z1151,Z1151⟩,⟨(R Z2184 u108 108),(R (R Z7206 u82 82) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5027 u76 76) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1402,(R Z6749 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2522 49),(R Z7399 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3579⟩,⟨⟨(R u79 Z557 79),(R (R Z5190 u78 78) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1847,(R Z6918 u88 88),Z1847,Z1847⟩,⟨(R Z2695 u120 120),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3868⟩,⟨⟨Z950,(R (R Z5478 u102 102) u120 120),Z950,Z950⟩,⟨Z2032,(R Z7054 u88 88),Z2032,Z2032⟩,⟨Z2994,Z7831,Z2994,Z2994⟩,(R Z4498 u93 93)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4912 u76 76) u78 78) u102 102),Z161,Z161⟩,⟨Z1189,(R Z5847 u120 120),Z1189,Z1189⟩,⟨Z2241,(R Z7236 u82 82),Z2241,Z2241⟩,Z3357⟩,⟨⟨Z375,(R (R Z5064 u78 78) u102 102),Z375,Z375⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6783,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z7451,Z2541,Z2541⟩,Z3649⟩,⟨⟨Z680,(R Z5253 u93 93),Z680,Z680⟩,⟨Z1873,(R Z6947 u88 88),Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R (R Z7623 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4012⟩,⟨⟨Z979,(R Z5619 u102 102),Z979,Z979⟩,⟨Z2048,Z7097,Z2048,Z2048⟩,(R u127 Z3057 127),(R (R Z4742 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5754 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2115,Z7159,Z2115,Z2115⟩,(R (R Z3122 u108 108) u128 128)⟩,⟨⟨(R u65 Z225 65),(R Z4956 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1303 26),(R (R Z6432 u44 44) u108 108),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2359,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2359,Z2359⟩,Z3458⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5129 u78 78) u93 93) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1763 u102 102),Z6849,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),(R Z7503 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3735⟩,⟨⟨(R u79 Z747 79),Z5294,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z6999,Z1934,Z1934⟩,⟨Z2869,Z7750,Z2869,Z2869⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4845 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1088 22),(R Z5791 u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2155,(R Z7190 u82 82),Z2155,Z2155⟩,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4999 u76 76) u93 93) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1376,Z6716,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3543⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5173 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1818,(R Z6902 u82 82),Z1818,Z1818⟩,⟨Z2667,(R Z7537 u88 88),Z2667,Z2667⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5440 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2004,Z7034,Z2004,Z2004⟩,⟨(R u113 Z2940 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R (R Z5811 u102 102) u120 120),Z1168,Z1168⟩,⟨(R Z2188 u108 108),(R (R Z7212 u82 82) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z343 79),(R Z5036 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1410 26),(R Z6754 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2527 113),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3594⟩,⟨⟨(R Z587 u44 44),Z5215,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1854,Z6933,Z1854,Z1854⟩,⟨(R Z2699 u120 120),(R Z7563 u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3883⟩,⟨⟨Z966,Z5490,Z966,Z966⟩,⟨Z2036,(R (R Z7077 u44 44) u108 108),Z2036,Z2036⟩,⟨Z3005,(R (R Z7843 u44 44) u108 108),Z3005,Z3005⟩,Z4634⟩⟩,⟨⟨⟨Z173,(R (R (R Z4918 u76 76) u78 78) u120 120),Z173,Z173⟩,⟨(R u22 Z1198 22),Z5864,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2326,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2326,Z2326⟩,Z3393⟩,⟨⟨Z379,(R Z5068 u78 78),Z379,Z379⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6791,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z7466,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3672⟩,⟨⟨(R Z694 u30 30),(R Z5268 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1911,(R Z6952 u88 88),Z1911,Z1911⟩,⟨(R u22 Z2766 22),Z7628,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z4028⟩,⟨⟨Z983,(R Z5623 u102 102),Z983,Z983⟩,⟨Z2063,Z7104,Z2063,Z2063⟩,Z3071,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4804 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1025 22),Z5761,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2131,(R (R Z7166 u44 44) u108 108),Z2131,Z2131⟩,(R u63 Z3139 63)⟩,⟨⟨(R u65 Z233 65),(R Z4962 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z6636 u44 44) u108 108),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u126 Z2377 126),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3465⟩,⟨⟨(R u65 Z447 65),(R Z5150 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1772,Z6866,Z1772,Z1772⟩,⟨(R u113 Z2624 113),(R Z7508 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3760⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5300 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1939,Z7012,Z1939,Z1939⟩,⟨Z2877,(R (R Z7760 u44 44) u108 108),Z2877,Z2877⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z5796 u102 102),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2169,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2169,Z2169⟩,(R u63 Z3232 63)⟩,⟨⟨Z300,(R (R Z5018 u76 76) u120 120),Z300,Z300⟩,⟨(R Z1389 u95 95),Z6729,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2477 u44 44),(R (R Z7338 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3563⟩,⟨⟨Z512,(R Z5178 u78 78),Z512,Z512⟩,⟨Z1824,(R Z6907 u82 82),Z1824,Z1824⟩,⟨Z2681,(R Z7544 u88 88),Z2681,Z2681⟩,Z3832⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R (R Z5451 u93 93) u120 120),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z2016,(R Z7041 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z7799,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4895 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5820 u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2229,(R Z7217 u82 82),Z2229,Z2229⟩,(R u63 Z3272 63)⟩,⟨⟨Z356,(R Z5040 u76 76),Z356,Z356⟩,⟨Z1429,(R Z6761 u82 82),Z1429,Z1429⟩,⟨(R u113 Z2531 113),Z7416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨(R Z591 u44 44),(R Z5235 u93 93),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1863,Z6938,Z1863,Z1863⟩,⟨(R u49 Z2719 49),(R (R Z7573 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z3978 u78 78)⟩,⟨⟨Z971,(R Z5506 u120 120),Z971,Z971⟩,⟨Z2040,(R Z7083 u88 88),Z2040,Z2040⟩,⟨(R u63 Z3024 63),(R (R Z7848 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4714⟩⟩,⟨⟨⟨Z183,(R (R Z4925 u76 76) u93 93),Z183,Z183⟩,⟨(R u26 Z1236 26),(R (R Z6012 u44 44) u108 108),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2342,(R Z7256 u82 82),Z2342,Z2342⟩,Z3399⟩,⟨⟨Z390,(R Z5089 u78 78),Z390,Z390⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z7480 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3688⟩,⟨⟨(R u15 Z726 15),Z5275,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1920 u102 102),(R Z6957 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2808 63),Z7650,(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R Z4038 u120 120)⟩,⟨⟨Z987,Z5648,Z987,Z987⟩,⟨(R Z2078 u102 102),(R (R Z7132 u44 44) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3093,(R (R Z4759 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5769,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,(R Z7173 u82 82),Z2136,Z2136⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨Z247,(R Z4981 u76 76),Z247,Z247⟩,⟨Z1343,(R (R Z6676 u44 44) u108 108),Z1343,Z1343⟩,⟨Z2401,(R Z7292 u82 82),Z2401,Z2401⟩,Z3510⟩,⟨⟨Z459,(R (R Z5158 u78 78) u102 102),Z459,Z459⟩,⟨Z1797,(R Z6884 u82 82),Z1797,Z1797⟩,⟨(R u113 Z2635 113),(R Z7523 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩,⟨⟨(R u15 Z762 15),Z5305,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,Z7018,Z1943,Z1943⟩,⟨Z2882,Z7764,Z2882,Z2882⟩,(R (R Z4154 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4868 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5800 u102 102),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2180,(R Z7201 u82 82),Z2180,Z2180⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z5023 u76 76) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,Z6735,Z1394,Z1394⟩,⟨(R (R Z2503 u108 108) u128 128),Z7368,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3574⟩,⟨⟨(R u79 Z550 79),(R (R Z5184 u78 78) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1831,(R Z6913 u82 82),Z1831,Z1831⟩,⟨Z2688,(R Z7550 u88 88),Z2688,Z2688⟩,Z3861⟩,⟨⟨Z940,(R Z5470 u120 120),Z940,Z940⟩,⟨Z2028,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z7813,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4446⟩⟩,⟨⟨⟨Z152,(R (R Z4904 u76 76) u78 78),Z152,Z152⟩,⟨(R u22 Z1183 22),Z5833,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2236 u108 108),(R Z7223 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨Z368,(R (R Z5054 u76 76) u120 120),Z368,Z368⟩,⟨(R Z1468 u30 30),(R (R Z6774 u44 44) u108 108),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2535 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639⟩,⟨⟨(R u15 Z634 15),Z5243,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1868 u108 108),Z6943,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2733 113),Z7604,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3990⟩,⟨⟨Z975,(R Z5614 u120 120),Z975,Z975⟩,⟨Z2044,(R Z7091 u88 88),Z2044,Z2044⟩,(R u127 Z3049 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4930 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1286 u90 90) u93 93),(R (R Z6152 u44 44) u108 108),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨Z2347,(R Z7263 u82 82),Z2347,Z2347⟩,Z3436⟩,⟨⟨(R Z400 u88 88),(R Z5095 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R Z7489 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3704⟩,⟨⟨(R u15 Z731 15),(R Z5280 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1926,Z6972,Z1926,Z1926⟩,⟨(R u63 Z2826 63),Z7734,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4049 u76 76) u78 78)⟩,⟨⟨Z992,(R (R Z5673 u93 93) u102 102),Z992,Z992⟩,⟨(R (R Z2082 u102 102) u120 120),Z7144,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R Z3097 u44 44),(R Z4766 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23140 ok23140)
