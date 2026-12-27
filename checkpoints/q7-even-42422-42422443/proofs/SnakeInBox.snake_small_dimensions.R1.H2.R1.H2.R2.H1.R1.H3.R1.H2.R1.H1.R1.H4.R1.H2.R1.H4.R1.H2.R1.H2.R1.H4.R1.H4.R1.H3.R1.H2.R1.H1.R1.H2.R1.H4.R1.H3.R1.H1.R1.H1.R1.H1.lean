import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 120953259130916) (lf 57349)) (node (lf 990879889489084556) (lf 1116971880478834704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1004413779926663224) (lf 7584211023) (lf 7584211023))) (node (node (lf 92918464454791) (lf 3285391) (lf 1062958370958917680) (lf 92918464454791)) (node (lf 127005875314855) (lf 7896134288639582126104) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222074355730) (lf 1080987063388209236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 122609640210514) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 10940022812) (lf 1098986069003206724) (lf 1187857)) (node (lf 12550856883) (lf 837765199477293102) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 860280997248581652) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 882782497342357516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 1117010366271782998) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 864786791604420654) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852597349) (lf 860288695038050342) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9002956945263654748180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3342661) (lf 882796793409601574) (lf 1597575)) (node (lf 1826971) (lf 8043483061248158040088) (lf 1826971) (lf 1826971)) (node (lf 1622212) (lf 9150593972437638709312) (lf 1622212) (lf 1622212)) (node (lf 70926084186217) (lf 909834889686761540) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1006739467) (lf 3375485) (lf 9002839868166017318962) (lf 1006739467)) (node (lf 1400875) (lf 9150666008041444212760) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 1004379691844468744) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131113) (lf 134155384815720) (lf 8121131113) (lf 8121131113))) (node (node (lf 720655664502898824) (lf 11678277678) (lf 1098993765584797778) (lf 720655664502898824)) (node (lf 16376021140) (lf 12483625018) (lf 16376021140) (lf 16376021140)) (node (lf 1135030266232520860) (lf 990873288258060308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349909) (lf 756690508969115664) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078634) (lf 9150548926545760272430) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274535) (lf 91266445205542) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 909820588183601188) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 990885383489945642) (lf 4630814725)) (node (lf 6509830161) (lf 7600842268271616311320) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 16643981396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1098986074036666436) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 878307490117713936) (lf 7748515317645549535288) (lf 15944059559941)) (node (lf 15839084684) (lf 9150368772665060474908) (lf 15839084684) (lf 15839084684)) (node (lf 1108007568553951430) (lf 1004411577682149384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 882780298319101960) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 102265520816186) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 15033761888) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668572) (lf 105015306240036) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067569) (lf 828743699055116308) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 95667175669776) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 9298023804341949300790) (lf 1581247) (lf 1581247)) (node (lf 1621361844068098150) (lf 122608700391472) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309861) (lf 134148203610148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 111055640952880) (lf 13355786375)) (node (lf 417827) (lf 7600923333064909127704) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 138555109113976) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 122609103142986) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973575) (lf 864780748853870616) (lf 1098986069003108412) (lf 1140973575)) (node (lf 1071961176664227982) (lf 10469670940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956256280) (lf 860278797688422412) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 68727732084845) (lf 666609716033650700) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876947) (lf 1135012670153392192) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 1117024660258488432) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 122610311200804) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 1062930883168141332) (lf 17248952545) (lf 17248952545))) (node (node (lf 85835946946058649289785356) (lf 7896071233846752313360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 9150449853951027707962) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 134155384815664) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 107757508788260) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 828753594659766310) (lf 548869)) (node (lf 778273) (lf 9150548910053085855760) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 7896134310629814681664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 105015709335608) (lf 16175194347) (lf 16175194347))) (node (node (lf 11342520455) (lf 3506545) (lf 6979977264) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 1080947480969510936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1089990970954113218) (lf 9150566962934502342742) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 120959097700444) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 990899677141106756) (lf 26939175854089)) (node (lf 16308986035) (lf 963865989043896366) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057749) (lf 860285395295158292) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 9002812825677532119052) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 1135043456478969976) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 9298023799943902789678) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 882810541465698342) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 9003074038853966594068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1062940778772955174) (lf 1335443)) (node (lf 1564815) (lf 819747501359153176) (lf 1564815) (lf 1564815)) (node (lf 1622152) (lf 9298276011418640646208) (lf 1622152) (lf 1622152)) (node (lf 62129454063665) (lf 945863686705791044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885902347) (lf 3359103) (lf 9002920932959310135346) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 837761900137103388) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499029) (lf 860278797419986952) (lf 7852499029) (lf 7852499029)) (node (lf 8121032761) (lf 8117197971152999383048) (lf 8121032761) (lf 8121032761))) (node (node (lf 87970662154376) (lf 1080959575597105187) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424767508531) (lf 12886278208) (lf 65424767508531) (lf 65424767508531)) (node (lf 794719) (lf 122605479460884) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 990873288056274964) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 8264843985735028801552) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 9150666020136072118318) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1062942977795899428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 990889780730806320) (lf 10000375941)) (node (lf 12953329821) (lf 9150368770466037219352) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929432590) (lf 131955757547606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 122608834707526) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094170578948) (lf 1008913528579162128) (lf 9002893914660080746552) (lf 1206980094170578948)) (node (lf 26941189349415) (lf 819740899725983772) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 74773770788872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1062924286098276360) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 1135009371618508858) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1080977171541786702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 12818284580) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034785) (lf 990873288056373268) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 8855220860888101011472) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 5369225264) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 101159096746020) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 6979813424) (lf 13355901063)) (node (lf 160531180961796) (lf 8265006119719660945432) (lf 160531180961796) (lf 160531180961796)) (node (lf 1513271052884099088) (lf 8855401038958056620110) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936103172250566740) (lf 111057654505546) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154239495) (lf 10939990040) (lf 120952453726268) (lf 3154239495)) (node (lf 62125695688721) (lf 131951865233436) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 882810539720867852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 76969035464716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876933) (lf 15033720928) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 7084369475098456277038) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 129755190755364) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 113259361976336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 123157785346106) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1004411580500721714) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 1062957271447273508) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 945847186716229670) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 9298167898639304491024) (lf 1319067) (lf 1319067)) (node (lf 13893165191) (lf 1080969471202066496) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 107764957872188) (lf 16040943823) (lf 16040943823))) (node (node (lf 92919001325701) (lf 3228021) (lf 1098993765584617520) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 8855401009271242670104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 9150666042126304673878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1062970465587028060) (lf 16577880247) (lf 16577880247))) (node (node (lf 44533509398537) (lf 107215269986368) (lf 990902974870585418) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 1135002774884286510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861204) (lf 882810540257738772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609204256988) (lf 882782499758440460) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1677893641) (lf 6862873421732043227152) (lf 1677893641) (lf 1677893641)) (node (lf 67624059232299) (lf 123156980039726) (lf 67624059232299) (lf 67624059232299)) (node (lf 6778560549) (lf 1004413778718703654) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 91264834125860) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 93463857463338) (lf 1409359877)) (node (lf 2214830105) (lf 963862689435271192) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 123159127523406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 990899676537126980) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 3506559) (lf 9003074055346641010738) (lf 11476770955)) (node (lf 15772016811) (lf 1080956280015552540) (lf 15772016811) (lf 15772016811)) (node (lf 7852433429) (lf 1004400582565707784) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315284664) (lf 666607517010395144) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 12215148598) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 1008911880922333248) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 1098983322371915796) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 747678905225494548) (lf 2023663) (lf 2023663))) (node (node (lf 828750302635262088) (lf 11275468816) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1423172670715281436) (lf 102266795671606) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15503777959) (lf 105014769811498) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 107756703318052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3342681) (lf 891813885987192880) (lf 1006706695)) (node (lf 15100813465) (lf 819738700702728216) (lf 15100813465) (lf 15100813465)) (node (lf 131405532684431) (lf 131956025983066) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 108864469794886) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 734172511369134104) (lf 1062950674377605176) (lf 10537246859)) (node (lf 61026049810471) (lf 837755298235498524) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967255) (lf 1098953083654496264) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 74772159889416) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190542357) (lf 105558753960000) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 136350717116500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 7231952420594004721684) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 8264961079325340647440) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 1116992771199762486) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 120959097602096) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 990893079265738788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 909834881834975280) (lf 13745036271623)) (node (lf 1368103) (lf 113259898847256) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 981902372551442516) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 1099000918181838922) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745239183) (lf 1008895936929988632) (lf 120953259130940) (lf 11745239183)) (node (lf 1369155862660497424) (lf 963856087936303132) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9224371956933029675210) (lf 105012756545548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 76971182948364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 1080977171206242382) (lf 3691192343) (lf 3691192343)) (node (lf 12953526441) (lf 7084387489496965791790) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 134148203995172) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 131951059927056) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1135009369000935482) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868452) (lf 1062954527366152242) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506487) (lf 120952453726244) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 828753594928267302) (lf 1335429)) (node (lf 1826977) (lf 6862891440528599253016) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 8855401031261475225664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 14966128700) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342585993) (lf 3252619) (lf 129749620686896) (lf 11342585993)) (node (lf 11342758024) (lf 9298140881439586730008) (lf 11342758024) (lf 11342758024)) (node (lf 5704933397) (lf 105014501302310) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 129749620686943) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907429036952849072136) (lf 117659019796566) (lf 1062970465587003472) (lf 82209907429036952849072136)) (node (lf 16443187349) (lf 100066833104950) (lf 16443187349) (lf 16443187349)) (node (lf 139103322218653) (lf 122605479264276) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 990868890815528972) (lf 974959) (lf 974959))) (node (node (lf 84122774184073) (lf 8264825971336519286800) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665770) (lf 8265069182209072152622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134156258156740) (lf 1004418176765280294) (lf 134156258156740) (lf 134156258156740)) (node (lf 3277077) (lf 1062940778772611108) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 7231952432688632627242) (lf 2483134469)) (node (lf 2214797329) (lf 6715398552731947221016) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173398212802) (lf 14362001492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17181843692) (lf 107759119622212) (lf 17181843692) (lf 17181843692))) (node (node (lf 13624369291) (lf 734172510832263184) (lf 101162049568824) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 95667980976156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 105012487749640) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200461496) (lf 828737101985251336) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10403094675) (lf 1116992774085738550) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 13825802318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 105014769303588) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 765693304540315668) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 1116985076229275664) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 864791189650931766) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 12818284592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 115454224236580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 101162049536048) (lf 4765048839)) (node (lf 8265006124671490523280) (lf 102264782405656) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1071978770998018190) (lf 136354475212896) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1062972120894373958) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 878297595049787416) (lf 1062950674377801784) (lf 10537246853)) (node (lf 131403384971431) (lf 864776895999770652) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510256153) (lf 1004384090159480844) (lf 6510256153) (lf 6510256153)) (node (lf 16846250171) (lf 9002893888271801679880) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981044251920580612) (lf 1008913531800387648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 1117010366607327318) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 14965932068) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 891794094777925652) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 8264979093723850162192) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624272032) (lf 105565599039546) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943819) (lf 129749620613168) (lf 16040943819) (lf 16040943819)) (node (lf 3178801) (lf 120952453562404) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188963496369373188) (lf 3178861) (lf 107759119401008) (lf 1188963496369373188)) (node (lf 100617059377319) (lf 123155503644696) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618214931) (lf 1135024762163740756) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 134155384815696) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 909834883848290372) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 9150548916650155622428) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956382669815962) (lf 105013292859412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 1062926485121433612) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893331) (lf 131952334995540) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 1597603) (lf 105014500917286) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 1062930883168305172) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 8265069165716397735952) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 113262583201856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980517101) (lf 882810542673657912) (lf 16980517101) (lf 16980517101)) (node (lf 3359035) (lf 990907372917112868) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3277117) (lf 129749620686884) (lf 90117)) (node (lf 990878240020267148) (lf 1134986279256752144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834057990151) (lf 131954281152576) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 122607895183416) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731907719) (lf 3375473) (lf 111056043720752) (lf 9731907719)) (node (lf 100617059360903) (lf 963853888913047576) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361377491) (lf 1117015860944044116) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 1062964968028889170) (lf 7986798647) (lf 7986798647))) (node (node (lf 9346855575561) (lf 10469531676) (lf 8117513256112264724548) (lf 9346855575561)) (node (lf 12282388627) (lf 864786797241565230) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 1004396185324437524) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 76971183046668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 1080987066810892384) (lf 14429642899) (lf 14429642899)) (node (lf 136901614182553) (lf 7896071250339426730030) (lf 136901614182553) (lf 136901614182553)) (node (lf 7047258181) (lf 1004403883113906214) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 990873288862040084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3162439) (lf 8707745999584586399782) (lf 1204363)) (node (lf 1237135) (lf 8264843990133075312664) (lf 1237135) (lf 1237135)) (node (lf 13289160840) (lf 9298167925027583557696) (lf 13289160840) (lf 13289160840)) (node (lf 62129722695761) (lf 1004413780731969604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812045835) (lf 3391869) (lf 882803390479368242) (lf 1812045835)) (node (lf 32438747488267) (lf 9298275989428408090648) (lf 32438747488267) (lf 32438747488267)) (node (lf 46734814781461) (lf 1004384089891045384) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 1099008064269221996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 13087653934) (lf 79724123619464) (lf 79724123619464)) (node (lf 16376070292) (lf 102265856360506) (lf 16376070292) (lf 16376070292)) (node (lf 138553297944732) (lf 1004423673115541524) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 909808493555646484) (lf 2105583) (lf 2105583))) (node (node (lf 101715094446217) (lf 6862891436130552741904) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078618) (lf 8855446057362144362542) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449927751) (lf 1062954526560845862) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 93463857414180) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 97860561813552) (lf 9463472261)) (node (lf 6510092321) (lf 7895990173451506008088) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 16912449620) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1098986069003329604) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 8117450199120411656248) (lf 9887580933094851559428)) (node (lf 15839084684) (lf 9297942725255005323292) (lf 15839084684) (lf 15839084684)) (node (lf 999917328870719638) (lf 1004418174752014344) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 74772159791112) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 16107503728) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709958095008) (lf 122607492284452) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067553) (lf 81367887380500) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 783705505637187600) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 12214501430) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098148) (lf 108864469516336) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326245) (lf 945853783786012708) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 5369200688) (lf 11208351879)) (node (lf 1368227) (lf 864774696976515096) (lf 1368227) (lf 1368227)) (node (lf 62128917192721) (lf 963883575726997582) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681428) (lf 1004418179181199434) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154255887) (lf 864774695835664408) (lf 111056043720764) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 1004393985764278284) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 666609717644263436) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537312403) (lf 688163) (lf 10537312403) (lf 10537312403)) (node (lf 12416639129) (lf 1135039058768003184) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 12818645028) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 1098959680723976212) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127537679366701088780) (lf 8043645186436697161744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 113262180548666) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 882810542271004722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 945863679390810148) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 90119) (lf 3408193) (lf 91263492030502) (lf 90119)) (node (lf 221199) (lf 8855419019271705673744) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 8265069192104676802624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 101162049855544) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122371432581) (lf 3539313) (lf 129749620490288) (lf 84122371432581)) (node (lf 8486322024707362447522) (lf 1116976278525345816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981902380672499858) (lf 8855446079352376918102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 120953259155548) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175837705) (lf 1116982328255512604) (lf 1062957271447568452) (lf 26939175837705)) (node (lf 16308920467) (lf 1008901985317683246) (lf 16308920467) (lf 16308920467)) (node (lf 53332555767837) (lf 1004400583371014164) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 7231952416195958210572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1253401) (lf 5756068777307456864272) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 113261375242286) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 1004410480183771174) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 91262686642212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 9002956955159259398182) (lf 7158066364012550996100)) (node (lf 1826959) (lf 864783497632940056) (lf 1826959) (lf 1826959)) (node (lf 1605768) (lf 13825114190) (lf 1605768) (lf 1605768)) (node (lf 111225898279995991998988336) (lf 945863680263340100) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5033517067) (lf 3383707) (lf 990889780731052082) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 864783497901375516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820693) (lf 1004393985495842824) (lf 6241820693) (lf 6241820693)) (node (lf 136905775554745) (lf 666607514862911496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 1080959575597277230) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 927847087629516864) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 1062954525352886292) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 81370840072212) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278484) (lf 783718703803252752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311931) (lf 9298239972726016966702) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 860285396771553322) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 97859890708516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 1098976173398310960) (lf 13221601413)) (node (lf 15100813469) (lf 9297942723055982067736) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644899552838074382) (lf 136353804124246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 945864786217418822) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930116) (lf 1080953530431176720) (lf 945857082321141816) (lf 1206980094371930116)) (node (lf 26941189349391) (lf 8855256896282189807644) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510272597) (lf 1062954524547579912) (lf 6510272597) (lf 6510272597)) (node (lf 16980599027) (lf 1098953083654111240) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 117659019165780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 107764957872164) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 1062930883168043028) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 9150368766067990708240) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010417) (lf 136351656640566) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742763) (lf 12818448432) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 882806686598234148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 129749620326448) (lf 13356032135)) (node (lf 160535408844834) (lf 8855301930079440338968) (lf 160535408844834) (lf 160535408844834)) (node (lf 12396716473473078771728) (lf 9150548944137946316878) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028083) (lf 122609103339594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 10201096216) (lf 6979977276) (lf 5301985295)) (node (lf 62126769446929) (lf 136349911810076) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510733439179) (lf 1004410478438940684) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 828739301008506892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312389) (lf 16107462768) (lf 10537312389) (lf 10537312389)) (node (lf 101717107875993) (lf 7896026214343152943150) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 129749620613156) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 882786897804951572) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736230924) (lf 9664364560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 131953878499386) (lf 1614019) (lf 1614019)) (node (lf 1639371844329750628) (lf 945860937054306354) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326259) (lf 1098986069003108388) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1098969576328527910) (lf 1106053)) (node (lf 1319063) (lf 9150666003643397701648) (lf 1319063) (lf 1319063)) (node (lf 15503909063) (lf 1116998268757901376) (lf 15503909063) (lf 15503909063)) (node (lf 16040943791) (lf 122608834625596) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268778629) (lf 3277173) (lf 120953259130928) (lf 10268778629)) (node (lf 101716168335497) (lf 9150548914451132366872) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241820755) (lf 9298276023513268551766) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 1098999268176199772) (lf 16577781975) (lf 16577781975))) (node (node (lf 82208726765350394861289480) (lf 1376291) (lf 990907372917112912) (lf 82208726765350394861289480)) (node (lf 12416606357) (lf 837769597523804214) (lf 12416606357) (lf 12416606357)) (node (lf 139103322218715) (lf 1004410478975811604) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 8707745985290935238668) (lf 1056863) (lf 1056863))) (node (node (lf 3825410069) (lf 7084234350616960499728) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 131953073193006) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 105014501179430) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 945847186716147748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 801734196187250730) (lf 2483101701)) (node (lf 2214830097) (lf 1008898685709058072) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 131955220676686) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175186156) (lf 1004423676336767044) (lf 16175186156) (lf 16175186156))) (node (node (lf 13624254603) (lf 3539327) (lf 882806686598266936) (lf 13624254603)) (node (lf 12550758539) (lf 1134999475544096796) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045637) (lf 860288693024784392) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 7748299118475156291592) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422773267) (lf 927841589735833654) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 1080969474960392256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 7231871355800711905300) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 92368641097744) (lf 1269787) (lf 1269787)) (node (lf 1423205656265465914) (lf 837769591886659638) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1108016365720617126) (lf 1098983323848310826) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408159) (lf 108856349163556) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 101160438923312) (lf 1543577607)) (node (lf 12953329809) (lf 8855256894083166552088) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998051014) (lf 136354072559706) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 108858631249990) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 92369916723224) (lf 1098979471933440056) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 8264979100320919928860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510272537) (lf 1099000913752653832) (lf 6510272537) (lf 6510272537)) (node (lf 16846315739) (lf 990866690986704904) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 963875884313002048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 138549740404820) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 122608834625572) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8707691946493453205524) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944730714125) (lf 8855256889685120040976) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 1135007169977679926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 122610311200816) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 101162049536036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271621) (lf 3228009) (lf 107757508788272) (lf 13745036271621)) (node (lf 30239724199943) (lf 10201235480) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834460741651) (lf 1008923970718318676) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980582645) (lf 122609640030288) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892722831) (lf 1080953530968047640) (lf 1098999263142838332) (lf 13892722831)) (node (lf 1369155863667154960) (lf 981870486714220572) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8191345281055680184474) (lf 76972794044428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 945832893064970252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 117658683621460) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 102266258800686) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 134155384815652) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 9002920916466635718676) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 136349106503696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 1098983324385181746) (lf 16175177963) (lf 16175177963)) (node (lf 3522871) (lf 6979977252) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7231952430489609371686) (lf 1597573)) (node (lf 1269911) (lf 7084252369413516525592) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 9150548936441364922432) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855513644349823500462) (lf 134153237332028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11342651529) (lf 3449251) (lf 134148204068912) (lf 11342651529)) (node (lf 101166412513416) (lf 8855446045267516456984) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995625029) (lf 107764958093380) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 129757338239080) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 123156577935456) (lf 1098999263142838352) (lf 79724190736521)) (node (lf 12349489300) (lf 1080963977402253366) (lf 12349489300) (lf 12349489300)) (node (lf 138553499295962) (lf 945860935041040404) (lf 138553499295962) (lf 138553499295962)) (node (lf 974943) (lf 747678904554389524) (lf 974943) (lf 974943))) (node (node (lf 101715094462613) (lf 8855121781696298680336) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 1080959575597416494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 990896932522786854) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 93461709930532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 882798992432857130) (lf 4630618117)) (node (lf 4362346521) (lf 6862972505321892069400) (lf 4362346521) (lf 4362346521)) (node (lf 981897982089117834) (lf 14630469716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 122608700686404) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 92369916657680) (lf 1098979471933276216) (lf 13624500363)) (node (lf 15906201741) (lf 783712102706954268) (lf 15906201741) (lf 15906201741)) (node (lf 1761367) (lf 882810539452432392) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 74772159692808) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 864793393975787578) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1376340) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321745) (lf 4228251684) (lf 6510321745) (lf 6510321745)) (node (lf 9445859000902036996286) (lf 765693305882492948) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 1134999474738790416) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 7896071254737473241142) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 6375833648) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 120952453464100) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1062950674377408560) (lf 9597689991)) (node (lf 303139) (lf 8043618169236979400728) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 138553498501216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1098987173548294214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 819744752580083736) (lf 990899676335603772) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 8265006121918684200988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120868889) (lf 105012755988492) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 990866690986868744) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046450943836164) (lf 1080969474624847936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 1080987067146436704) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 115461539381284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 909808493555843092) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 105562780467216) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922744) (lf 864793388674187322) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943787) (lf 129757338239024) (lf 16040943787) (lf 16040943787)) (node (lf 3211569) (lf 6979813412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496839159814) (lf 3195245) (lf 1062957271447273520) (lf 1188963496839159814)) (node (lf 96218610196615) (lf 131951596797976) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222141603906) (lf 1008926169741606996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 990899676335702084) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 9298167905236374257692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1810525) (lf 122605478903828) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1098955282677268492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268893319) (lf 136350381572180) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 9150422825756193669166) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 122606686961702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 1098959680724140052) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 963849490866536464) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910645915652) (lf 12885590080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484325) (lf 882806688410271800) (lf 16980484325) (lf 16980484325)) (node (lf 3391803) (lf 115455700910116) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 134148204068900) (lf 155653)) (node (lf 990879889489035404) (lf 8265105194513416765456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504854511682) (lf 136352327729216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927727) (lf 945860937456959544) (lf 7449927727) (lf 7449927727))) (node (node (lf 92919001325703) (lf 3457393) (lf 115454224498736) (lf 92919001325703)) (node (lf 127005875364007) (lf 981868287690965016) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953375891) (lf 1117024657037197396) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 1098993770618060882) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854093) (lf 927831143905607708) (lf 945863680867319876) (lf 26939175854093)) (node (lf 16308953267) (lf 11678318638) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 105013292957716) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 990868890009862156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 1117015863829921888) (lf 12282159239) (lf 12282159239)) (node (lf 9150449853405433495704) (lf 8265006131814288850990) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7047258149) (lf 105014501015590) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 1062930883168501780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3211591) (lf 9002893904764476096550) (lf 1335435)) (node (lf 1564823) (lf 9297861658262689251352) (lf 1564823) (lf 1564823)) (node (lf 13289160840) (lf 9150666030031676768320) (lf 13289160840) (lf 13289160840)) (node (lf 62129722695729) (lf 107764957970500) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885787659) (lf 3416479) (lf 9002893911361545863218) (lf 2885787659)) (node (lf 10994520702000933650442) (lf 783718704608559132) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158293) (lf 105012487553032) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 1099008066416705644) (lf 8121131065) (lf 8121131065))) (node (node (lf 87970662170764) (lf 1008901984982138926) (lf 87970662170764) (lf 87970662170764)) (node (lf 1499191) (lf 1080966176425508922) (lf 1499191) (lf 1499191)) (node (lf 138553499295900) (lf 105013293416468) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105567) (lf 81369229459476) (lf 2105567) (lf 2105567))) (node (node (lf 101715631349897) (lf 7084252365015470014480) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998013082) (lf 9150593962542034059310) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7986798663) (lf 1062972118746890278) (lf 7986798663) (lf 7986798663)) (node (lf 3277083) (lf 990885382684229668) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 882803388063301680) (lf 10000343173)) (node (lf 10805813401) (lf 8264925054926368129048) (lf 10805813401) (lf 10805813401)) (node (lf 44535523139655) (lf 119861129461846) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 1099000917779185732) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206973497100812292) (lf 927831143100301328) (lf 882806689014251576) (lf 1206973497100812292)) (node (lf 1933452) (lf 7084369465202851627036) (lf 1933452) (lf 1933452)) (node (lf 1108007568553951382) (lf 1004423672310235144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332443) (lf 990866690986606600) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 16644374648) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 105015708942372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 882786895388868628) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 7895990169053459496976) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 117659958689846) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 122608834625584) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 97863514603556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 115454224334896) (lf 13355835527)) (node (lf 1400995) (lf 7896071238244798824472) (lf 1400995) (lf 1400995)) (node (lf 1513271053890756686) (lf 1008919572671791182) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724918087124272316500) (lf 1004423676739420234) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301739535) (lf 878307490654584856) (lf 990902974870536252) (lf 5301739535)) (node (lf 35737416622097) (lf 119857237147676) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 105012756086796) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 9002677717688710758412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86321931657349) (lf 1335380) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622839) (lf 1135043456814514296) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 6980100132) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 882786896194338836) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 8265006115321614434320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 12482936890) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1004410480989077554) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 990899676335603748) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 882796790993518630) (lf 155655)) (node (lf 778267) (lf 8855446040869469945872) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 963875879145603136) (lf 14430101703) (lf 14430101703)) (node (lf 16175194319) (lf 1062972119954849848) (lf 16175194319) (lf 16175194319))) (node (node (lf 92918464454789) (lf 3178869) (lf 134148203872304) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 1134990677303263256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1089988771729391762) (lf 9150593984532266614870) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 122610311299164) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361882121) (lf 1134996726765027356) (lf 1098986069003403332) (lf 44531361882121)) (node (lf 133602945163411) (lf 1080959579355742254) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057693) (lf 1004403881905946644) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 76971183144972) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13745439023113) (lf 756688309945827344) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232307) (lf 11677630510) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 1004411579695415334) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 828753594659684388) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3195211) (lf 93462515286058) (lf 1089541)) (node (lf 8191210140627507527822) (lf 11275534360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 117661569302606) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991730552880) (lf 1004418178778546244) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9597722763) (lf 3408255) (lf 1098976173398556722) (lf 9597722763)) (node (lf 12550791339) (lf 11275567132) (lf 12550791339) (lf 12550791339)) (node (lf 7852433477) (lf 860280996443275272) (lf 7852433477) (lf 7852433477)) (node (lf 141303956283577) (lf 666607515668217864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 1080971124630487086) (lf 1812111379) (lf 1812111379)) (node (lf 65424767508519) (lf 105564391243840) (lf 65424767508519) (lf 65424767508519)) (node (lf 778327) (lf 1062930883168428052) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 1062930883167944724) (lf 2056415) (lf 2056415))) (node (node (lf 828746454143238280) (lf 837761899331797008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 882810541734133802) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 101158828245028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 101159096746032) (lf 13221666949)) (node (lf 10805780625) (lf 7084369463003828371480) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717255) (lf 138552827412566) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 1004418178912763974) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 990893079265935416) (lf 86321394720907)) (node (lf 61026184060967) (lf 7084387479601361141788) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120885333) (lf 1062972116733624328) (lf 8120885333) (lf 8120885333)) (node (lf 16980599019) (lf 9002812823478508863496) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 123156577386580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 107758515421220) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 1098959680723877908) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 7084369458605781860368) (lf 14698111115) (lf 14698111115)) (node (lf 70922862567473) (lf 138550679928886) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255266859) (lf 6375997488) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 101160438923300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 134148203708464) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 9150449835259330035736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1513271053890756624) (lf 9298122896727891165262) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712114419) (lf 1062960575552520266) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956875) (lf 963859940656201752) (lf 129749620490300) (lf 9731956875)) (node (lf 1369129474381430800) (lf 138548935098396) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 138003542139083) (lf 1004411577950584844) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 882782497342259212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 702645114753925252) (lf 16643981379) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614297257) (lf 8264961095818015064110) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 129757338239012) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 117657408552976) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 136351925076026) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868458) (lf 105015306682418) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359031) (lf 111057654333476) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 801731997163995174) (lf 1138821)) (node (lf 1319055) (lf 9298275985030361579536) (lf 1319055) (lf 1319055)) (node (lf 14430036103) (lf 1135012667535818816) (lf 14430036103) (lf 14430036103)) (node (lf 16040911055) (lf 120959097602108) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342520453) (lf 3309941) (lf 1062970465587003440) (lf 11342520453)) (node (lf 101166412513416) (lf 9298122867041077215256) (lf 101166412513416) (lf 101166412513416)) (node (lf 5704933445) (lf 9150666047623862812768) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 1099000919389798492) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907356971112272592904) (lf 1376419) (lf 1098993765584617552) (lf 82209907356971112272592904)) (node (lf 16443187379) (lf 864791195288076342) (lf 16443187379) (lf 16443187379)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 990868890010124300) (lf 1007735) (lf 1007735))) (node (node (lf 3825410057) (lf 83572547584016) (lf 3825410057) (lf 3825410057)) (node (lf 67623924949035) (lf 136351119769646) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 122606687223846) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 990883183660941348) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 7231925411090868355114) (lf 4630585349)) (node (lf 4362346525) (lf 1080956279747117080) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 136353267253326) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541484) (lf 107759119401023) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 734170311808974864) (lf 891813885987225656) (lf 11476787339)) (node (lf 15772115115) (lf 6862972507520915324956) (lf 15772115115) (lf 15772115115)) (node (lf 51132995510293) (lf 828737104602660872) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708437688) (lf 9002677715489687502856) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570453523) (lf 1008906383028650038) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1116998271979421760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 105014500835364) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 7748380189865518874644) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 1008898685172187152) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656064114716) (lf 8855274924974350483510) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 66528037642343) (lf 105015306240048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 111055640854564) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 945857082320945200) (lf 2617319431)) (node (lf 15100813457) (lf 9150404799263056248856) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 138553095848026) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 122608834904134) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 783709901133471768) (lf 8707809059874974351416) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 9150422815860589019164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885273) (lf 860268902083624972) (lf 8120885273) (lf 8120885273)) (node (lf 16846315707) (lf 1062924286098374664) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980732527781374738436) (lf 963877535526600768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 1008923975550238806) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 111063492804644) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 9002839851673342902292) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537051025429) (lf 7084387473004291375120) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288176160) (lf 9150666024534118629430) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726091) (lf 12818645040) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 1062950674377408548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 945863679390810160) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 117657945423896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026200147) (lf 1080981565829988436) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114405) (lf 122610311200848) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222795) (lf 1116982327987077144) (lf 129749620686908) (lf 11745222795)) (node (lf 1466419) (lf 1008892084881096732) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 122604942589964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 990868890009763852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175955) (lf 123151745450019) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 837765193840148526) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 860280998456541222) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 990873288056635412) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 138548129792016) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221260487139394) (lf 9298167921729048674362) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980484331) (lf 101161445589048) (lf 16980484331) (lf 16980484331)) (node (lf 3211577) (lf 129749620490276) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 882796791798988838) (lf 1138823)) (node (lf 1269903) (lf 85772107743256) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8265123235300205346880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 891820491177246788) (lf 1974385) (lf 1974385))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 1099008059235991600) (lf 6198790635083801870468)) (node (lf 101166412513416) (lf 9150593950447406153752) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045651) (lf 12818645087) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 134153237332072) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520417976457) (lf 131952670957680) (lf 990907373722501202) (lf 88520417976457)) (node (lf 16376070322) (lf 1116992774421282870) (lf 16376070322) (lf 16376070322)) (node (lf 123160135155868) (lf 945837291984273428) (lf 123160135155868) (lf 123160135155868)) (node (lf 115457138689183988937637950) (lf 81367081975828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462601) (lf 9150269686876188377104) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 8265105211006091182126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449944167) (lf 1004423674323501094) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 828755793682972708) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 8707746001783609655338) (lf 2483200005)) (node (lf 6509830169) (lf 7084333434206809341976) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 15033172052) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986913395) (lf 1062957277017636932) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 878297594512916496) (lf 7453367412465659838520) (lf 7453250302387237781643)) (node (lf 1392780) (lf 8264925057125391384604) (lf 1392780) (lf 1392780)) (node (lf 5839151175) (lf 1004410478170505224) (lf 5839151175) (lf 5839151175)) (node (lf 8389615731) (lf 828737101985349640) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 12483584058) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 14362673238) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095471648) (lf 12818186276) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 765693307493105684) (lf 2105473) (lf 2105473))) (node (node (lf 85232590957988797898440714) (lf 6715398548333900709904) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 107764957872176) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227941) (lf 6979715108) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 1098979471933243440) (lf 10134560903)) (node (lf 319523) (lf 9297996766251510611992) (lf 319523) (lf 319523)) (node (lf 62128917192783) (lf 136355548954736) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 1098987168514957382) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 837759151089598488) (lf 107759119401020) (lf 1171471)) (node (lf 1071961176664260774) (lf 9150449837458353291292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967193) (lf 76972189581324) (lf 8120967193) (lf 8120967193)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046451145187332) (lf 1080971125838446656) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405158271937331224) (lf 1117015864165466208) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892581) (lf 122609640030244) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 81369229656084) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569877) (lf 7600923328666862616592) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 7896071256936496496698) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 134153237332016) (lf 16846250187) (lf 16846250187)) (node (lf 3244337) (lf 129749620326436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188963496839159812) (lf 3244397) (lf 1098986069003108400) (lf 1188963496839159812)) (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 1117012562409111636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 115461539561554) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 107759119499332) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 9298275991627431346204) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 828739301008605196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282175639) (lf 138549404860500) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 105564793733166) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 8117513229723985657876) (lf 3260681) (lf 3260681))) (node (node (lf 8117288054694580748428) (lf 1008885487811330064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565910645915652) (lf 117660629778496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 1004410481391730744) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 1062964968028782628) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1099008059235991588) (lf 286725)) (node (lf 270363) (lf 8855401004873196158992) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 138551351017536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 1004418177973239864) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778631) (lf 3482023) (lf 120952453726256) (lf 10268778631)) (node (lf 127005875298439) (lf 1008889885857841176) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605092909203) (lf 1135043453861691476) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 1099000918718709842) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361898509) (lf 981874339434151964) (lf 9002956971651933814852) (lf 44531361898509)) (node (lf 12550824083) (lf 95668786593838) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 122605479002132) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 1062926485121531916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 1117024659922944112) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 9150449847353957941294) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 122606687060006) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1098959680724336660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3227975) (lf 990883183661285414) (lf 1597579)) (node (lf 1826967) (lf 783718704340123672) (lf 1826967) (lf 1826967)) (node (lf 13289160840) (lf 9298239982621621616704) (lf 13289160840) (lf 13289160840)) (node (lf 62129722499121) (lf 122608700489796) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033271307) (lf 3539325) (lf 9002902918560800620594) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 819747501627588636) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241820741) (lf 122604673597448) (lf 6241820741) (lf 6241820741)) (node (lf 8658034793) (lf 630578718649188360) (lf 8658034793) (lf 8658034793))) (node (node (lf 87970662170760) (lf 1008913530592428078) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 1135009371954053178) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 81370840555540) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 945837291111481364) (lf 2105535) (lf 2105535))) (node (node (lf 6789122479188201341064) (lf 85771570872336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 9298167915131978907694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1098983323579875366) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 93465468026916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 97861903990832) (lf 13221568645)) (node (lf 10805813393) (lf 8855220865286147522584) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 123159664394326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 1004413780866187334) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930122) (lf 1008895936393117712) (lf 8707746009480191049784) (lf 1206980094371930122)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 105012488110088) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332411) (lf 74773770403848) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161436819) (lf 1116994973108994106) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 16912810108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 122607894986788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 81369229557780) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 8264925050528321617936) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 123157516910646) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 122609103093808) (lf 8255283307) (lf 8255283307)) (node (lf 3211559) (lf 1098976173398310948) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 120952453562416) (lf 11208417415)) (node (lf 1466531) (lf 8043645190834743672856) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076880) (lf 8265105228598277226574) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798484) (lf 111063493050442) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154239499) (lf 10200834072) (lf 115454224498748) (lf 3154239499)) (node (lf 62126769446959) (lf 123155772080156) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357961242) (lf 1004403881369075724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492541) (lf 747674506507878412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537345173) (lf 1597524) (lf 10537345173) (lf 10537345173)) (node (lf 106115288719529) (lf 6863008546213539004462) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 14966128676) (lf 1925351) (lf 1925351)) (node (lf 9482761497348356702400) (lf 7748515297854340235284) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85837127663781805736280076) (lf 9150449830861283524624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 117660227125306) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 891817741525762098) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277107) (lf 107759119400996) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 91264834207782) (lf 155659)) (node (lf 86441664369572614215221262) (lf 9150593946049359642640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503843527) (lf 1008911876090396736) (lf 15503843527) (lf 15503843527)) (node (lf 16175194287) (lf 1098983324787834936) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731907717) (lf 3195253) (lf 990907372917112880) (lf 9731907717)) (node (lf 8486322021408760414342) (lf 8265105198911463276568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1089990970752647314) (lf 9298167937122211463254) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 1062970471157170268) (lf 16577880279) (lf 16577880279))) (node (node (lf 44533509398541) (lf 105564391891008) (lf 9003074065242245660740) (lf 44533509398541)) (node (lf 133603213598867) (lf 1116988376374771758) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556701) (lf 105013293056020) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 990868890009960460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31337759285257) (lf 6420151563962208682000) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064422427) (lf 117659421818926) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564517) (lf 909832139229970470) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 882796790993436708) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3244363) (lf 882798990016774186) (lf 872488965)) (node (lf 1318945) (lf 92369177968664) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 119860592590926) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 990899682979577924) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403029131) (lf 3473791) (lf 1098976173398753330) (lf 10403029131)) (node (lf 11745452171) (lf 92369446404124) (lf 11745452171) (lf 11745452171)) (node (lf 5704818709) (lf 860285394489851912) (lf 5704818709) (lf 5704818709)) (node (lf 140754200477940) (lf 7231790284410349322248) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 963875884648546368) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 1062972117538930708) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1098959680723779604) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278472) (lf 864783497096069136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 7084387493895012302902) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 1004411579963850794) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 4026925092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3277145) (lf 882806686598234160) (lf 1105927)) (node (lf 12953329817) (lf 100065759117336) (lf 12953329817) (lf 12953329817)) (node (lf 113813078204559) (lf 123159932829786) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1004423676470984774) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940491) (lf 1116982327450206224) (lf 101162049732664) (lf 9731940491)) (node (lf 25841409253391) (lf 102265050841116) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167513) (lf 1098983321566609416) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 828737102253850632) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 131952670539860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 122608700391460) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 9002812830075578630164) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 100065222246416) (lf 14698373275) (lf 14698373275)) (node (lf 70922862534705) (lf 7896134305132256542774) (lf 70922862534705) (lf 70922862534705)) (node (lf 7181262891) (lf 115461539381296) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 945857082320945188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3178857) (lf 891820483057057840) (lf 1122313)) (node (lf 1315106069256880132) (lf 9298023787849274884120) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 1062972121162809418) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 963877532842246168) (lf 1098993765584617532) (lf 9731956871)) (node (lf 1369155863667154990) (lf 7896134290838605381660) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510733373595) (lf 1004418175020449804) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 909804095509135372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 1008919577168183374) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 8855256906177794457646) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 134153237332004) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 123154966773776) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 138550948364346) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 122607492726834) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 115454224498724) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 9002812839971183280166) (lf 1204357)) (node (lf 1564833) (lf 6420169582758764707864) (lf 1564833) (lf 1564833)) (node (lf 15503777927) (lf 8265105220901695832128) (lf 15503777927) (lf 15503777927)) (node (lf 16040911023) (lf 12818645052) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268844169) (lf 3342709) (lf 1098999263142838320) (lf 10268844169)) (node (lf 12349415590) (lf 8265123213309972791320) (lf 12349415590) (lf 12349415590)) (node (lf 7852433491) (lf 9298276037806919712880) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 129755190755432) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849072140) (lf 1376323) (lf 120953259130960) (lf 82209907429036952849072140)) (node (lf 16443138197) (lf 12215189558) (lf 16443138197) (lf 16443138197)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 1062926485121794060) (lf 1007711) (lf 1007711))) (node (node (lf 84626873552489231146975240) (lf 7895891089861657165840) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94902964506261946789871642) (lf 138550143057966) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443547845) (lf 945860936248999974) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 91266444738596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 828755793951522858) (lf 1409392645)) (node (lf 6509830173) (lf 1116985076766146584) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 138552290541646) (lf 129206509461643) (lf 129206509461643)) (node (lf 17181843694) (lf 107764958167108) (lf 17181843694) (lf 17181843694))) (node (node (lf 11476885643) (lf 878285499884830736) (lf 990893079265771576) (lf 11476885643)) (node (lf 102816082649227) (lf 7084333436405832597532) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 1004403881100640264) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477880) (lf 74770012209160) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 1080963977066709046) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1135012670488936512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 122606686879780) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 9002758786880050085908) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1080956279210246160) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 105015708942384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 5369102372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3293533) (lf 990893079265738800) (lf 4764803079)) (node (lf 15101075617) (lf 7084387477402337886232) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998050958) (lf 131956428636256) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 1062958376529264710) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 783709902542848024) (lf 9002956965054864048184) (lf 10537279629)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967253) (lf 666609717040283660) (lf 8120967253) (lf 8120967253)) (node (lf 16846250203) (lf 7748515291257270468616) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046451145187346) (lf 1008911880586788928) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 1080981569588297814) (lf 66524816023607) (lf 66524816023607)) (node (lf 843811) (lf 122609103093796) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 882786895388966932) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537319477269) (lf 102264245534736) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268019740704) (lf 9298239977124063477814) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726059) (lf 6980100144) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 1098979471933243428) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 990899676335603760) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 119856968712216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 1117010363385823316) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 14966128720) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 1134996726496591896) (lf 134148204068924) (lf 13892706443)) (node (lf 63225878437907) (lf 1134992876326518812) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 1099000914021089292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 76972793561100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 123156241842260) (lf 5838921751) (lf 5838921751)) (node (lf 12416524441) (lf 8264979110216524578862) (lf 12416524441) (lf 12416524441)) (node (lf 1990819) (lf 1004396186532397094) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 81370840432660) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 7896134284241535614992) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459212463387459588) (lf 9298276008120105762874) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175177957) (lf 882806686598291512) (lf 16175177957) (lf 16175177957)) (node (lf 3277113) (lf 134148203872292) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 7748515307749944885286) (lf 1204359)) (node (lf 1564827) (lf 702645110390882328) (lf 1564827) (lf 1564827)) (node (lf 13356277897) (lf 8855446067257749012544) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 1004411581708681284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3219847) (lf 7231952437086679138354) (lf 1138699)) (node (lf 12349415560) (lf 9298167903037351002136) (lf 12349415560) (lf 12349415560)) (node (lf 51132995624981) (lf 630578720997998600) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147497) (lf 134148204068959) (lf 8121147497) (lf 8121147497))) (node (node (lf 720655664502898824) (lf 878307492130979886) (lf 9003002015344788996178) (lf 720655664502898824)) (node (lf 134152768077972) (lf 864793394311331898) (lf 134152768077972) (lf 134152768077972)) (node (lf 1135030266232520860) (lf 1004418175557320724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 81367887282196) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 9297843639466133225488) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 8855401021365870575662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274567) (lf 105014501376038) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 882798990016725028) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 990885382684540970) (lf 4630683653)) (node (lf 4362346513) (lf 95667712540696) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 16107044948) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1062957271447494724) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 864780748316999696) (lf 882806687403638840) (lf 1155085)) (node (lf 1933482) (lf 8855220867485170778140) (lf 1933482) (lf 1933482)) (node (lf 135804116164807) (lf 891817738707189768) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 74770817613832) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 927843788759089210) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 14631108698) (lf 135802102669491) (lf 135802102669491)) (node (lf 141302345474209) (lf 14965669924) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067577) (lf 9002776801278559600660) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 7084333429808762830864) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 8855301946572114755638) (lf 516143) (lf 516143)) (node (lf 1621361843598311524) (lf 107758515421232) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260709) (lf 129749620228132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 107756703416368) (lf 11208302727)) (node (lf 352291) (lf 105563317338136) (lf 352291) (lf 352291)) (node (lf 53331750412305) (lf 138554572243056) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 1099000917913403462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973579) (lf 864774695634100248) (lf 1062957271447273532) (lf 1140973579)) (node (lf 1071961176664260750) (lf 113260167282716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248956272724) (lf 122604942032908) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072701) (lf 666609713080860684) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 1116998271643877440) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 1135030262674980960) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 120959097602084) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 81370840268820) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569869) (lf 864770298930003984) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441922720) (lf 8265006138411358617658) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250155) (lf 134148203995184) (lf 16846250155) (lf 16846250155)) (node (lf 3326257) (lf 909834881834975268) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 108857020432432) (lf 84122371432583)) (node (lf 100616656707719) (lf 138548666662936) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020455122562727954) (lf 1135026961187029076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 115455701016658) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 10469269532) (lf 1062957271447371844) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 819750800967778350) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 76969840869388) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429659287) (lf 1008923975214694486) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184553) (lf 7600923345159537033262) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315726437) (lf 1004400584578973734) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 945837292588253204) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 1080943082922999824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125357547602052) (lf 119859653066816) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 1004411580903374904) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 1098993765584617508) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p30853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491e2ca83fea48b017c0358426a48701ac2d8841c8d97099c36886cb0621490607c80f500550fee1f183fa804315ac010828ca47f0f14346817d0699247e0e5891ea47b125c25884ad1ecd407e36785170e1512361f8848c9e6b48f479a84b9203d48f625284a11e6548ee1e380f10ee9488e0bf9222a47308d41d49237836a07923d7c8150f5d48d636883a0a467135c2668c16a463135c2668b54951f136c26b84cd151d48be30586090af548b61e2817d069128a69168a2b06ae28a2916c35b06b22c52915c05f008a0272883cf6f0932441a914c3e3007e056443583fa891b19642464b1d963a28da913c1c101a207ea912c7550bf21c22911c5350d26104c263502b8a6a1f449078693098d3cde79b902b09464092910c251035512360a3848ca43f0fbc2f0857aa43b15ac010828e8a8b14c412887570a890e8e1e183a2a437084410d81a6a43309442a247d38b9602942ad82a910da201c3e94b1d966a0d5458e5217a40e091410d81fea42b04f42475213803e0272908c493094e3f8a907c05f051d483629985350911482e2d785ab0e75482615683a085fb098417e5207848a069a5c3c2e9170d48161f8813d0919480e36883a2a403301457583a917d90f763ac83dca3ff0fc424651fd8b3e015c2df8079110721d43bfc8590efd1f5644187d4a3f7038c16a43a587860e928fcc3c30da20e928fbc1c3040147d612380d702490b861e382e0a3e70f0412483d8a3e3160c2df51ef85ba47b630b86130af547ae12f80a5055515263b08548a3d33d040c88ebca3cf1ca438f86b6a3cb1d0437951e382fe13128f0c03b07f9477e108821b0351477612f80ab05550ff62c483fc903f216440f51db8422086c0d75139826200f4252916922c605623cdc8590f3521ae410879d900e1e7236ec5670ad21b723e8c5b122711f3e1e0876504091e4623182410e9a14a430183bf01c60e1c42d885f1156221c3d887d511521e4444291d905aa045c08c862b0c5a0a842d08055014a00bc2e5857f05561f443e7885911321dcc43587c90022156c13b81750d02083c38e81b30d760e928ecc603077e0ba407182d2a3af03c409251d58eb20f7a8e9c74507a54746294874d08c614f28e7c25307bd1c4606b80d10e22018c01551cd87c616241fc51cb8b0e1bac2f75035a0720cec81a51c987da14dc29a841ca34309548d051c78eca095a8e2c191096205623f0c0ab055104a644e87e0824704a410a812284af14c412b8548a38703cc0904feb9fd6163c2c5910e9fd73fa42c38fea836315ec33585fc835b06b410981b0a383051c2484337877a0cda8dfc779103146f626584d314e5464e1dc9192a37700d41fc51b987da019407e841ca36f0cec89c51b5805644fc186834ca36702cc21d51b1838a070421d51af88c611744f451ad901246ae45587d4a353085c114812083c714a429e81e3234f21743d4c8a50f5146960bf81ae9063220c41846cd8d9a1b2c2bd51a384a646860788126851b098c146519f816610f289cc26322710f861e083e0a33b082c08b515d8a6e03f48ae519b816610fa22bc3ed05c2115c035841ca333145c387519781e2048a8cac81110c3218c430519384860f5a8c8c53307861b6c39d420584ae0f82101c203042208128c7c4b9025e056a8c6c5a700b2102a8c5c24d035d4626136918780ee46163dd8779913e1de28c1c60f0c691ae63b286388d6b1ae439086b4a30321f43de426f84b600e4137517f8b9217aa8bec5cb0bd545ee12281aaa2f30fe42f79177903621f644c887ca2eb1bac33351738d2e06241a6482b9056227440b5171905622743dc516f833e0664116516d8aea15841ff516b894a04c40ad51698b1e09ba8b3c697031213128b2c15b22c71efc3ccc8810f31458610a821305c21cc41a747758c1e0b8231cc5310a9117c61f787748bdb17c42a685ec8c6718cc39186388eeb178405d843c8edf16043bc877f0ede1dd444788750cca154c2df515f8db20e8209cc57b0c36192c39d4137827204dc11651598fc2227444647c5a2b21f128aec61908ad44ae1e3861905c10b7e1e382de8e2307b40f980d1045a04dc895470f8e1e1c7c388512b84c6036c01581ed03e644aa8a6c53708ad20a642c88288f9b45343e648839156220a411c89d10551dae3b58822a2b7001c00085a104e9456644e886ea2970fac8a54fa18b9617247d05157913a1f32416c8251059212600380030b960aa23b8c77110914556004800122a7167c20451518b7e21c63b788708fcf1dc43f348258ede20928a7c6a10b7d453644e88788f8f227c3e3514b8b2e0ffa16dc3c705b5452644e87c4a28f1f948a2c8990f9d450e4438790a283060c0c3802aa27f06140c0802aa27b05ec0bc802a87bf0f041ef513b81c60b9408c513980d60a3a1eac3b907a90206040808d005544de3938723055e0b7a89ac4d909ae132c5494a01940227f426889faa267124c25390c0a1b318a431390d8a26329f462c84d3189525760e081c5087d24b6259849b21ad09b612d826c923f1c9c38f82b307492336393871f03860e8a45ec8bd12ba2304174891e917b22f449682e5119944be89786270c4641a2897d06b0c5243d245ec2e705d622f2896c0632257019c116512985ce0bac4e5512780960ffa892c495094e3df21fbc3e3095e0fda891c24307a5) (ReplayFast.packedGroup 6 0x1d9495a52c5819216fc4388784a50f03741059286a4131d3490491d0a58721c443d52c18f86208295fd1ab0f1d023604680d502454af689f834ea577026409152b98db613e295bc27106714ad6127837d07c14ace2fb857aa5630354067802a8c0b1b0c0da83bb0a1a1d0c11b852910b621743fc87a911020e741cd81e503ce1bd43798587014a172c320812f0bd621e48ab81290f6a0aa417e86830c0a1eda957c46305d649d2956c17d069949c63009270a557012406d52a987aa49fc08b52a781de049a951c60305ce4a8a952c2ad05bd4a8e941888b0c554a8637a87af8f5e229a364c0f3024d06ee0dd86c907394a7e15082c0a53b03c48fa529b842a088c0d4529982fa0d3a94bc05f05194a56904853ca33b46740f35293849618e2948c1c509ed111e300844689d31b04274528f881a1152946c15103c94a2e206845925131cc42635287873a0a8416f5285846e14f2941c23525031d3c1ea527f8f26204293ec0f105bd49ee28c9266a4f31d441ea527781e2498a93ac75107aa46568ca853ca4e705f40d5527181ca111a937c8850c59222e409888aa4db094431c526b84aa151a934c2550c71499e1258546a4cb03c415692638c1e0b7a930c61905bd495e30382d489cf1b042735249844606ba904c6f5110221728fdcfc10c7e3ee28f7c24907c1474e02d805d0459471610788668f2b045c3158795111546ee00e809ca36b1634927518f881a131a8c4c0e5023145e63068636a2eb3ec42c68fc0a2d3183c16e4801900221928b0c2a10739161e37985870de91e461e18790a2a70f1c92b471180921c4222bc3c708ad1f4e12f87d2a2770f148da41b18b2606c289cc3e322f140ae131902aa2470f1c8f741e3846e078a883c03323112c761319248945348f488348b380624712458c58f22e922be1df91fa915b0f1c90448ab94522c72454c3b923a5229612d913887fb0f8c1fe48a387c646ea3f0c5cf0fc1227e10b9160840b1d84102489d87ca454a44cc03d22d1221e2c7826c90c700fc8c748598b0a09b217cc26105f109a612d826887af0ee41eb42d3877e0b4a153c25f054d0aae12f82aa8553097c1544855847e44ea29ec5290a7910161f2840488170f942054339877a0ce213bc25d04ed09d612e827485ab0efc16a442f87ce10ba19ac3bd06690cce1de833287330eec1cc426b84b609aa152c25f05490bfe13082fe85f7098417d48158772448a1e9c3b907a50f461dc83d087f30f8c1fc43f7807e0fda1fac3e307e911f61f4847c880f0f94203440987ca102223dc3e908f512061f4848089d314ac27444478a5e111a409c8151025200640a88008fe720543f94795902a1e52107c863041d1eb643187ac906b218c41a480790c621523c9c8630f251e8e43187a2900b201c40247df900e1f7a3e1c8070f851e36403878c8f03201c3c047eb900e1faa008c8590021215e42c8856907f216441f478b90b21e2a425c8591095221644388849067221c4194881914a228a429c8a510a51fee45287fa8f6f22ac3db477391561dca3fcc8ab0ff11fb645587ec837b22040de48939102224a427c881109d200e44088028fef22043fb483d913220f2417c899105d1f7644c87dc8f0f22643c3484d913e213241dc89f10751fd644f87f48fb7227c3ed47b5913a1ed23b4c89d0ed1210e44e88428e3b22bc38e486d91661c72434c8ad0e39219e458871c8f6f22a438e455b90d2156a3dac8670ab51ec6436855a841f1edc10747a58f6a083a3b9c7b1041d06f63d281bc80231dcc008476d8eda00423b4c7690021497e02683fe872f0eec1cb439b87760e6a1cec3bb0739139e29584e6889714bc22544498a5e1122218c3e7086111fe1f4847ea24b12bc892524787d6491a91ac3c324691526298854887bb0f041ee52198a624862907c263241d449e1f59126a3c714d48f1521f84ca487a901c3c3240548561f89214a36f16c48db51d1848247428c9c751232547762e791dca3af094c8eb51b187de46c28d9c3ef2365470632c91c0a3370fbc8cd52438b1609ba8cfc3ef233d46361f2918ca2db012c8b64775878e1dd28afc3c322bd0b761e382dc85c70f1c171445b8a6e116a278c53309e10ffe1f583fe88830fbc220443b87de10ea21cc3ef0871115629b845488a714dc22944598a6e11621a5c3c506950d3e1e2834e86a30f141a8448987e212221d3c3c3074d0e861e183a0873f0f0c1cf428f84c60a3a145c26305150a46131829089230fc4248448b87e2122a144c2630511132629a84c8898f14d426344c58a6a13121a4c3c506910d361e2834ca26f03d489b431184ce0c4215cc265057110761f6841c887b0fbc21e443f87de10fa247c3f1091d130629a84c0898714d426143db87820f6a1ecc3c107b113e629984f889eb14cc27a44f38a6613ca27bc53309ed25761f7895c8a8714c42a145418a6215022a3c5310a8d48fe1f69242a43b0dbc91f520d87e248322bcc5792439497612491d4a2cf14d48b35173878a45ca92dc04d2295226e30786368f43226c3d0525985b603e4078809c8f671ecc1075257827a04dc8f191b8a4ab21ac1fd502b82fe40ac0d447ef91361fba929c063045945668ac82fca4a30934093524f8cca22561fd881f11293cde09792289e6b3cd479b524d849e0f7a925c79b1129492603192410519)) (q (ReplayFast.packedGroup 6 0xe241d686eb1aea368c2eb82bb27f94f8667e89110632369c9f583131afa361469a8d9f0b0a0f0c1e383c127f609ac9f08b1f0f821efc1c4878b112635d433085d705760eb49fec2b919c2027c01c80c8a7f70c643508da69223367c6c086a912220f0c1e0939b852e2c7a488d3fd062e35f469a8d9f0b0a09ac6c287bb10e21ce439383c1071235d413293fb0ce619b433a8297122235e49cd8b330b7618c42f9859b0af54e6e30e86252736368a9fdc3c127f54ff66cf8d810e4e1cd41e08da70d621a8c9fdc297166925460ee8d8481d312bc6c440e78f364fd469a803d04b632641e183b7078a0f1c1e0815902b608c460a8bdb17022ee44a88673036a05c460993750fe2083c07480e700214fe61d68bd8a7ef193433c53eb8c824fac6be53f5826204bc6cb93f11af94fce26a847ca7e30f0c1e293ef828e196418853ed8baa17f29f5c3c3078a18ec31f8311028e365a94fc0bf253d363e2e58d8f1ae94f6e13493db01894fa600180050556451c17f53e789d6148a9f2cc2506b22efa9f0cda31b0a1cbc39383c127c2369a9f1c159249619929f0c7090dd62cda9efc57f27bb18942f54d8f87860f1c2e285c9057202ec6c751eb8b9647aa9edc7870f794f662ca93bca2c705648b18858a7af17ac2a885baa7ab167c02b840aa7a7026c0d753d1807a4f3e0ac93cda2c609b29e5c7270e6a1ada9e4c59f23e14f1e323813508f94f1639387350d654f0e13686652783224c3df53bf8b2e4ef602383fea777193490a53b98e4e1cd435753b7878a0f1c9dac05f05114d36301934ca7670eec36187b6a7631fb440452a98e9e08fc17592a890db204c43653af80824eb61fa92c1a58209b29d5c26504c60b729d4c48709914e9e3b192b4a74b1d6c31852f78cae4bda9d1c6c30de90c7e326831ea67300ac9209338a74300f4134539f85be0b84158827d0af54e7631c821522994e6e2eb85fca733086c27c53978e421cc43185395849e0f629c9c07927234614136538f8eba1aca9bfc0ed01de00aa9a5c75d24cd022e045807f005549fe93f83d6873706d4361839aa6771a541a852d58d0a05dc19c51a386fe4d2a2bcc25301e215e49bf82de991f14340f3457984a64e148eb91d501e2099415080b126f24e0413891a301ae035496c91c707be0f64390837306be15e43e88c5925aa2a7c99d9141191d4b565738be9178e29e41d692d526ea4e363f787fca6774cec54f538b8e424e0a99dc4c7191d468e9c5823703a24e241b98253270a468c8eb82a1017e475496c936914fe4cec52c538ba7120dcc12993852346475c06b8a1ca713094c1ec53878a1a2d4a9c2c37526971d7c1f051a389ba468c8eb82a1017e035c96c8aeb269608f45f6933b836a0eb499d52a1875a4a8299dd33b25a9468e12991a306be0f629c1d13f00560c0c1a6538185c24dfe39183dea6fb0c1c1d151a3a3ae4de4078825307be1c8c17091a307821c94021857904ca02c402f802b02821f443af872123aa137426984c119254dee8a084c6a6f3094c9bbc37107b1323e26a8c8ea6eb0d640b8867f06714dce1dd86c30c021eda9b8c18909914dbe27f8a24a6db06fc0fd536b89ba44c20a0c145028208b2592cb2516c64b54558536994fe143450e536782e205cc5e2536598b229e426d8c3ca6c70dc439183e0a61b03ec306930ca6c3070c1d2535f88ba30d29aec61901fa11629adc41f05314d6604c8126a4f3090c93c5357a6ae17e43195357a4f64d5406b92baa6ab27cc62c846318b94d4e11f91d90e9e46ac40483d6a6774cec0f3519d84661e4c3d6919c8f2b1d341208794a6a305dc342820f0fe20cda3d5c0f905060b823d3c1b5077608cc3d381e1020a042c3d287a1032d1e9e3d587a70f421dcc0848196a67f186499f534f85b6088c1a852098d8648229a6c2e90c554d2e2868aeaa69306041a453479066217a9a2c189098d1fce3f9886ca52b1d0c94a5343a4820b829a0c5ff250d4cfe07e82e0a67b0724116533b8f5a1ffa950c1b50d864a840f347af8f5e1bca99cc2af05bd4cde1dd87f90ee60e6c0b782f506994cd6438855aa66709e416e82db0e624cba998c2e1265f088c1a74785904a1e12996c1b90735498607e9260a6570314994c78d10414c9e4388818a64b0fec7d852d184964b42991c04b248d4c8602291d300554c7e8e9809ca63b0874093531b84aa152298cc41108a94c5e0e28515040149d61219274a62b03b40925313839e0e8a988c255261f1d5c31c530d88221162985c55f23354c261ea81e7260f1eb44085305a5820fea3cac60101ca1e52981c2150c714b6696c82ad07be084410a92d6a54b1cac95253018ec6473a93dc75724f54b4e0da92d2a5ff06fc0e0802aa5fb05fc26352d3875a4b4a8eac25323a94bee06485ef0f1a21fa97cc68f0e754bde329873aa5eb0924979c76307bd0b4e30382d2a5e316fc977c8710f754bb601d80c8a5d7177c15c52e9848a06ba973c6cf0a261c32972c0e30c061e52971c2ad254a08748fc52e1875e1d141ea52df84664b6c302c3ad0c094b7607182e5022d4b6e28687430a794b66156871f0e460e9410e92a48f230ba43c852d7a54a1cac1d252d5836a4b4e361839ca5a31d842a352cd8e8a4b32967c7630c6d4b361ea86f525972204405416582ca057c01552c984f20d3c1118774a58f) (ReplayFast.packedGroup 6 0x35241fc8bffa6a23544397821f078a0f1c1e08001007600d42058cdb194a12ec02f8d3d05220f2c2b48e57240a355427c8d5b09ca2ffaa11c875103e501467c94231ade501e2c99406a84712b41fa542183f205b2a03c3c5078e0c6438286790ad20a2c148805f053d501601f83fb094612e425a8d5b1ade357c32693e18b264e6e3828678a72704ac09783111a8139b69a88d511ac60f141e393cb1d460de46528289051639b400e801f0ace15a46a083c3078e0ae469c826100ae167c1f188a3102e1dac204840b088612ec21e91ff1aaa356c2e7939aa66b12bc67c4f3789723cda74bc0411d2e09b28bfc05700f1063e01e818f272544c632692049d470a4c9db4e978f7621c49e44e6d87860f141e382890516007ca034e4b89464eb244ec89d1c6e392c6b14e5b81620ae272bc5670b36467c22184089c97010474b826d0f82207c8e64ccf814a031244ec89d199e370c67e8e3d1b7a18946f8d42304d537ae35493c89bcf508c1364dc3a6a20f141e3859b0b3e0a4402f8cbe999f4d446a88d690b3e34f431285bd10e621f4667917f1aa9333e665917d1a7122769a8889d1c3a354472b804126a209b43e087bb0efe207c43883fb199e18946e14ccf878a0f1c2de85c30b360a4402784db00f1227644e8d4b006a167c02b8ccf10ea16fc1fc881710421dac3c0840b09aa01e26d5c5670521333e01a859f00ae20a43bf881f081601e426783fa913b167c02b80331139332e1e183c7195b178405d82b8913b09b43dc87c10f761dac3bf8871081601e426a85be87cb039c9a883c3078a0f1c898855d0afa157c2b085970b2a0a44027801d003e017c15c8311195a227472d8e9d1be635bc7518db307ca167c13080330b9609b43dc876b0f6a102c32384bb23fe3a1244ec3c3078a0c441e382b9113a379c6a08ded1b5637c41f2859f04b600cc2e5826d0f721dac3da840b0c7e37aa44ec3c3078a0c44112873504c2190426391ff19962274a0284971c95227635083c3078e0ae42cf94210b7e34e444e886e999719047288d631cfa00cc25e8497026a09b49f0847c913b167c1f2876b0f6a22742e785cb088610f47364caf8f7209aa656cccf199632fc6638ca5195a32bc2e583e50b3e1a8412d8641266a16faa11d2ef0b7950862cf85bf10ee507e3e19402a80b39446a88de71cb600cc32086a10cca4f0442c513181ce0f141e3941f051244c404d9404a263039c1e283c7283e0a2439a9351044a131c393821722621a6c31c941da81a311c9b58a74a2631cd49a88225098e1c9c10b941d05261adc31c9130a83f039c02f941da6a210a2a0dd40d14ea506626e8c46a82f004c1ff541585d60ba45be541394fa5026a048bcaa823005c1ff540f93b6270417389f0a81b12ec89884d109aa29e2a05c4e515c950261aa83591809501e2b48310a80b089410b925f03514fae2c093eaa5e316149788858a80700cc42c54018b0a16fc6cdcd9b10ed4ffe26a84dd14094ff6504899d09a6283a9fdc52f01d6083a9fac19100f1458e0979162a7d7190433053e190961f029cdc6470f6937ae25d91ff1bd5004600887c0a6a30f141e38e0f8b6201ac1484da39b461aa43528e9c9b4738243508e0e9b3f17548cd4d938d5e44c26c4c01d01b534d602085912759039e69a80e71b12363e2c88cfd808209b43e0881f07f1039e6c980e719fa01349238da31b3e188c6c7925f0afa34d46d3c5eb10fe366e3e1826a9b2f1ee43e087bd10461e2c43e842f018a11842f54d85a60e07926c0c19500f135e62c28d75808212549d64ca98b3e1012488c7050639039e0738ca912213386275919a99534fd46548d35007a35d43e0879b02a6039c2578d89116233840ec8d849953039c25781911b124efc65449518f821e6c56640e7a7ea35d43df88931a6a00f43e0879b02b635e46c08da712a2368c6c787bd10fa039c6c283af0bdd360607393eb0cce0ebc6c249519a6a00f49fa89511b3635d43e0879b02b6039c1e187051b0a2fc61d483af17e135f631d82fe9af334d42c28d9e92a34fd469a803d1aea1f043cd895102b535d69d08d3499331f041364acd83260562073c0e71b0924462588da68cc31a84258866485971a8433240e989720fea073cd351b3e1614330803d04da1f043c5814b0786085c10f83c70782039c6be80e919c207ec0ec8acd071235d416585d70572027c06442cb858a03a60738d7d1a6a367c2c28661007a09b43de887d07860f1c07483891aea0aec05882b91b4635e42e293dc81d319841658da707860f0445880e917b5039e1658da707860f0418a93f11b2e2444073939a922334d46cf82cb1b4e0c546c085850cc200f413687c10f364fd40a58217043e0f141e08ce103f60764562815306b24f2c56e40e78596369c69a8d9f0b0a198401e826d0f821e6c9fa80e71222056a073c2cb1b4e34d46cf85850cc200f413687c1075a039c488c4a31b1222c62cb9126859734d46cf85850cc200f413687bf11261f043cd87b910864fd40a58c9907860edc1e283c7078219749f5832306420d4c17a93f11b2e45ac252847d03b207540eb8667116233841d68da3175e2dc415d93511aea0b2c6bc46619b3e33f448883191b4e1a8469a8d9f0b0a4f8413587bf11261f043c58cfd12220de418c8da727d60c4c6be8d8507860f1c1e08be10cc2))) (q (q (ReplayFast.packedGroup 6 0x39b61d793f8970300fc1e183c1193a370c6b48d3d0b8a0f2c1fd882110361e7443e815b27f217ba0c7c0e927e2346c66d8d4b031e354467c83c3078a0c440958d5b094218fc5c08665007e39b440e83fa9cdb00fc3cc87711c0b4fcc0ac4b81807e128444a418fa7e2356c250863f0ade370c69c818f1702199c446884308fe138c8cd8d550156173c7024b81a7e2356c250856f1b8634e403b83c3078e34f41648d4917020eac5ba4b81878e0f045c04e678ed21e5a728c3c3078e0f045be83ab16e5063e9f8818f19f20c4c6a28d490ade370c69c8d5b0942392e7288d3c9c0b455c6e18d3900ee381415448918dd6199c448887d239538161648d3c9ac7452413a4d1b81d2352c2c18d6281d34fc407485910b1e38a47208315062e37e4688803d05464e843e0879b159b12645664cc7802e008c06d495187f645dc2f547e183224f3a074ce6d0fc203a49f88d751a3503a66638e6d008209b43e0881f01d212bc151804112a209b2151c12b05452ebe1d68bae998f39b43f08cc71a4a01049f88e671c963812733c04127e20c5473e8e9d1cce09b2736ccc71c6d399e31f84a502621ee43e087bf10861e6c449847d02b2135433247e1862e35442b785610626399c6748df9009209ac3dc87bd22ae1f746e18dad1c2201dc3f081011b7a0b241e582ec8fc336f46e18dad1c2201dc12e872705920f2c15f87e11c3a388430e8d9f016617f480f80da9ccf0c5c9f88da3275d394603b83c707820f2c1648b809c3b0b241774dc387860f1c72d4da3895a12547424cc7998e01046e18317062621643dd887100ee16846d14dc3998e4fc46e18d1b092a385e020930510b1370e6e18cc69bdb0c5414b4dc3808221646d8c7c1103e33c625783fa998f09ac3dd887100ee16842de8dbd0c52389265fc2c91b7932761e183c70bae396a5ffc4e508612eee0118310947b46042f5489d8b3e20b631185bc8fab167c2ddc6290b7916961c493e88b4718942dd44738afe167c31185bd258617aa217c82d085d0f9617482eb14790f8e8c293a0879b0f0c1e38172872319342bd438f8ef21eec13442a382620f0c1e293f10622193c742418f825e04c46a093f11ab505ce16282bd0bae0ae2084c77f22fd01de1f2807701cf039c2c285831a95039e71b85911ac501de1f280e726a222745ff825b0faa38dc7288041031e3a8c663805704da1ee43e0877f103e01e403b83fb1baa08e43b5915701ce4d4472883e51c6e3a8c663805706a60f8c64e83c3076e0f141e08109021633c415d8db11c2e05cc1518379162a2c7c0b88cbe82e708e464e83b705ca0f343f08e670baa467c2218409080e15442d185a502e60a9c1c8838f23890a8e64e80e726a208941e183c50e6a0f1c1e08dc3175e0e246f693f116d20a8c2648e7d0ed211cc5dd4dc387860edc1e08171197e136c5f04cbf87120e3c1998abb8fde1e920c7ce0900824d4472883c30e4e1cd41e0826d0f821dfc55d8cc700ae01e40c78077031634946e186b1062e37b470b8dd5053e042c1e58cf1163e0aec65f4dc39c120f141e0829f11552aee020826d0f82207c1e283c700be0a442ae856927962aea65fc3891b612aee1fd84ad094e3a749cd8e888fab039c1f28bff113a1c9c39a8abb0d3639b435885930ce61f541e283c7008209b474b87bb10e232fc0378e1d0b360a7c1454cbfa6a20f141e38dc3197e16ec02f861d052247c62b385fc9cdb039c1f294249c3b010413687bb10e247c255dc0e707ca2ffc55d8e1d008209b43e0881f114639b26d1cda323e139b65ff865d078a0f1c736805f1d460a442b48e569cdb4d4465f86a11d2d387613587bb10e2039c9a883e51c3a167c8a74e578646354418e4deb90e216ea3eac0e726a20f9470e859f04b617941e283c704d61ee43e087bb22ae1dac3bf88710b7e16f430e87470bfa159c2ea85d7052238846d6804f00be1f842048cbb0c06111401987d500ed2aee07383e517fe366c07383e517fe4d446f58e1d0b3e16fc2de8e57197600cc55d4e5781ce0f947518e569577039c1f28bff113a09ac3e0877f0f721dac3a393511c3a167c2f2805700ee102423086010faa2aec0a58e6c9577390430e93c90e0a38bc7088217043e0f1c68881ff03ba12ac55d53c98b2619e42b785fc9cdb0f947208d110632395e3548df89bd7039c1f28cfd17fd35461e183c5194b04ec18847d585d24d343ea88ae97ff22746a58d631cda395c5ff876b102e501467c8ca51bd635ba652d3511aa21a849e44bff913a352c7368d631cae4d446a8859f17fe33e401f940510421e743c094231abe12d465285bca7270bac1748b80994b357c67c83c3078a0f1c65282910ad235240ee939302b532966af8cf9042e087c1e3804f00be329403b8d4903fe34f40ee82e91575508e44e8d4b1cda358c72b93511aa2167ca118d6f0b261c1433c856f0bfa18742de542397fe33e46a58e6d1ac612e4a03c6a118812ffe44e8d4b1cda358c72b93511aa22ffc6af94251a8a501ca118d6ea84b4d44751842697ff4d446a88bff1bd635bc25983fb103a224ca118d45062635046a486410dda199aa11c6a3279137ae18c8d4526a237ac6a84bffa6a235442cf8035194a3a8c6a28bff1a91395e9a88d511ac6167c43788750ed6207ca028cf92846357c72b8d6f09660fd272bc3191a8a) (ReplayFast.packedGroup 6 0x14cc2688c52a79b00dc0ed84b702b94eb66b3803b0b1a4eb221cc5350a6614dc21d8439004615bc248488d911a20829cdc5330a6e4e6c8d98cf493ef14d429b864513ed4e6e9828e05272302fc16152fb8dbe3a6c0e892faa6e31c9439986b699331e2c64c53058a6614dc05d85e108812a6625e841f1ca9287e54c86df143e2a7e29885330a352a6654c8a9f1ced4b0e2998537087610e400a855f07fd2a7e39b87250a6218bc54f8a7918d3117453d4a9f8a6e29c254cca7f143e1c140f187250a621ccc357940c94b7180407291c494430bac9824a1f95323a342988533143e288452d821904420c640ff4a99953234a47508e8d143e392c70c8e810dda12745464a999d1a14c42998a1f14420864110814b03fd054e9e68152952f14d42998cec943f296c746872d0e4a0864110870b063207fc50f4a67a496199a52dc72514b6299c396870a950b0a042bd4a679d1a14c4634853314ed296e74685310a66296c50f8a219442299c54b850d1531299e2808507153d287e29885330cde48347408493150a2a1c2808a1e94b73a343968725043208842998e1907c208040ff83171c960e8c7408a5b0e1a367c735849309ca2a1252dc5332586299c52d83ab15314b0e2988c6998d22a7c2818a8698d313fc27e8a8c93ef12f472a42d381d60b4a090c5350a6e4b0c4fb8c690242117c503536f8e5a1c9492f925b0b2a1c22984c84d1031078e0f187370e4a18da8e5c4391cd5319e29a89ed0a6a14dc633845f1859319e2988535188d078e29885350a6e4c240f18e77235e319c2308a0483c7078c29985351889078e2988535188e4c2429a853703c6117461641e3a396089c10c809703c606a299ac4b909463a84993ce9d1d01078e984874d0a6a4c9c0f184fd1871078e05f814b0a6a3a340fc8ae3036e078a993c12123954c2629a8c48824308ac10c8120a60b1d3c300823f08c249bc1eb49f7845614d410c853708ba118c09089f6a58708ac2988535043214dc6338c8b08c22814090c097024149be937880ea39714d453a5181a5961bca8b2d39100f9407e24a8e4b19dd3a8e09e84909c9714d42998e4a9d3b19349064e8983f61472725c13d091533b61f891c099c733b491f8ce29c0b14cc29b8dc38baa10e237bc7430ded36c636d81cf0749365e1d783ad14ad25462e4858912a10e06127838107c135f61318296944328849b78a229adf1d6c35b4d6987ea357e99385bc9ab71aa42df4d55a7fe4ff2330c5810cc135063cd884b1c0934e602c827497ff029c5ff4d2b8ab211fa692c0a70b92365a687c46f09f6343a68dc1d922d5343e27884e5187534260ec916504d934062ea843c99f329cc26e8c3c99e31a842dc489984b6226266dc567051933562f0843e997f15fc44e8c9ba5de09b25e9c0a701892f4628d81c50a492ee60e284f8976717245bac6230bd52c063df88930cc1224619d828e911b1e740ac47c98e521c84373c6770e111b9634b93708c8b1074030842a8c870acc0e5839e876f04d417f83b704d9168e13a82f10fba1f221dbc1290f710ed601182b8876708d498441d7826a191c23f4133831e04cc0eb8e10854f4fec43341d7837a343a099c18f026633a466a81bd808216446d8826c8267063c07481bd1a2200f46f18c9b00ee0c6c19083b3076a38f42c5826d0f721f043df87bd0f76455c094879b10fa21c40998dad1b86157c2b78dbd0cf21a6c71b85a10b4504ce4018353025e01dc1db83890b96075c17f82f9054e0aac37386e50c860cbc16482d1059e02a4433888d041e08c409943b5993a164c6d683891b7a04bc03b83c3078e0b249d08b010f720de40948d7d0cf10ece68880770786085c10f83c70dbe0ecc71e8c9d0e0a36b471781ff0712077465f8ab4876700f464d858b04da1ee43df87bd22ae04a4401887d03ae36b46e185c50bdd075e0978077076e0e242e582a705560bfc1d983b505f217a416882cf0152190c322874f03ae0cbc8e241bd8082164413687c1103e06f46788d08837b01042c8826d0f7a21f43dc812922ae34d425781bd1a0232746e18d2b0b8a34149ee8d24837b0e240de82a7054a15643f2c00f05fd06f63f2807682670e2440183b104761d141eb88111012083c3db813301521b040de488d87860f040a983af163e0ddc52b47e5859234120c7c0e91a96336c0c78d491a8a35045ba8cf9063235bc2c68641095a1f9469c8c9d1b8635a42e288908fcb351418c8d6f095a19042c68d4907121f9400282a307860f043768d5f03f22b441d78bda8fcb0e2432082ff0fd21f94094884b228a223433386eb0dda35a46af91dd1aaa367c27184eb08fe356a5bacb751a811fae17f87eb0f612dd62578b7497031d2c1eb4b75825e352403b83c3078e2e0469c83891a7a0b245ba4b81993a370c6b485c50b123a22151c8950ccd063e66d818f266a350403b832705452b262af856f0cf10a8e15181f91a920f0c1e283c114a32b1c5db83a917610a8e2538d5e831f350403b832707860f141e0818f05462ee45d9835b17a229443398d4907562f4a528c35306390a8e67c8077064e0f0c1e283c1177229445d981671a920ea4564418f82960d4c18d40e9a7e203a468d8d4b19b6356c0c78d6f062e0c5467c8d451a920a8c2518b811c9634e2744c03f07860f041fd882110361e7443e815b0bde)) (q (ReplayFast.packedGroup 6 0x1e346674007800e381400393052721001e00785310a66100c21680070072002423a826f0f821e2c2388e6f0a3a029c0e880c888e3003c2c2803904de1eec438862508e222345788cf11ce111d6201842d000e002401c800f0b0a371c6ed924308e317240538af280134ffc01c800f0b0a392c13787c1103e11c41fc80091c5911c629885330bf2146a003c42d18ca00ec63d80068013370405f822b0432389c0928629021e11c2003c00f0e6e1c943188e4b1ada35744b1857f0076002400180070a6a388c6e088630b9218949ee887910461ed4218847708ea31d24b1c57f005e000429885351aae34fc65385c90c4a107c9ee8d530b3e12f44b18c8a88e314d4299847098cb31946b6842d27fe31dc6a78d3f001e16047258d5d1aae128405383fb18e2356225bc445096d31ee9ff8d4e98ef31942018d6d18ee2a7c6f04c77880610b46328d6d18ee2a7c7384c7798ee4ffc54f8e4498ef029c0078583153e39e41fc8c71821e4caa632c5e518a702fc1624af59bd62062579c5310a661f043de878b10fa03242f781d10dbe147a578ce4b1cc61f0440f8af10f12388a578c3e9092a4782505c5a100aa09d2238c9ff141611c45034a998b42167c533cd37247e354a4fbd32907f1258e43c887b0ed621c420584d10b7110b69f98403817e08641108403085a348c0fe896292eb14d429b85a10b3e33fc91f8d1492c734cc00787250a621ccc35786a113ee2bac2808c58885b100c216896312ea392c39287330a661abc53384e5092631f2533ce87095231024fbc53318a525d6216840312c6392c00786a10a6214cc74384e5189e14d429984d11889258e0078e7112ea1a844b149758e4a1ccc35749638a62398429d8c58911b14d429b85a10b3e364491f8e4690c714d429b85a10b3e362c91f8e1e908f392c716479d8a6a14dc6d4923f1cbd11e629a85331d4510b62018e4b1cf63a5400787250e661abc24b94068807211c92d888d10c638cc01d800f0b063a7473d80a707ce14d4299853712ea30e461d8c2b12c60fec23b8479085a205c3b487b5009e100c3ce49759d3a125473d4863911a25d42538862905714c429985051055218e05f886292eb3a7405f872d0a62086411085331c5a13946878c4f0a160804572488d9d3a02fc7318e651c46126c431c531043208842998c3b187a14041008ae0908f3a7405f8219044214cc6918d1703fa347c272884709262bca423cd171a463a7468f84e50e5a343c29885331057142c627426f8b0a09ba3cec59b2392393a0ebc4e5102e210c0eb83171a851e5e299853723651dc63cb815a896b14c429987050a410ff62c8826c801f0ff425a8e3b0b2e496c1ff804b001d11fe23f85310a6a31dc2698c82801f33d470c83fd1d3a3a0400785310a6a08641108d2903f6076424c87708f1322c42988219044214cc92d8e88896b0ff474e8e81092a1e2425a80411acd1e262c88d668ee32bc42698af4896f01642d38408896b0fec40b83f307fa3a7474083e90a6214d42998537096a31ec6398c6512ea11dc4fb85670b361ed421691ca896b003c29885350a66134c63884b518f213fc28d8e8c896b003c269853509ba31dc33983fc893b18fc533916a87fb0ff4007847f8a6214d40aa43fd801e062c39285310a6a1ccc6c9415589aa5062007d39b1cd612dc2e4849d1c76055474684b51d02139424d87710f123a8431f847f001e0014218882b07f91e2625a8e8102aa3a349cd8e6b09ca127471d849b096e1dc40eb8def0f120c5c69447718b92211c3b8882f103a10c400183fc8f13127471d81551d1a12d4740849b096e00fc0988788896b055474684b7093a38ec29a853307e247046f78e4b1a5200fc25a812f0f1322341fe41e380c247220aac4b7093a38ec2f281e30e5a1c9429885330a3614740e8878919ea07e46948709007e4cd474e83fd18763a0441084790f3a05523c4c5330a62147428d84b7093a38ec2c4939b1cd617242f280a700764bea24ec5310a66127428d936f0f111c1e39687250a6214cc384851a893b2a6474088631d4212dc2f2939b1cd61cb439285331d1a1c1c24e84e50dd231fa3c4c789153314cc29a848b241a287e2b0941090c74c9c50f81e3044e086425e8e55083e496c0d4478995323a0225bc78919ea3a6c29a85331cee3a041f891c11c96122c9068e9d1bde34a400b812b0c76158475088631d1a12dc1ff8e3b0b1a48a2431c5310a664c8c9e6851b0a3a38ec36f81d10b1a199c92588629cef1e2467a8e9b0a6214cc73b8ea10c7e4eb474693230a36147471d86df03a207e42c684a11a5200fc533815ca75b39dc750939b1cd6078c272849d27f939de74d939b1cd614c42998a9f1d1a13942498c7b0a7639da3c4ce9b273639ac2998789153e3a349d68e3b1d3a3a04272849b18754eb654f8593273639ac74680bf0a6a0864110853307fe496c00b8d2903fa122c0ed940b1d012a7e3828a9e8f133a6c75087891d1a4fcc7258e8127fe38ec25093aca7ff165492f53fd8a6214cc63d87250e661abc2688c7c9533287c0f1822704322a640d453f3817e14c410c82210a663a229e6c5350a6612e42528e3b1d02491c00b848a8f133a849cd8e6b014e4ff49f98d2903b603243c4879927994ff601b8d2927e74e6c73581e31c963a0427287250a621ccc29986af189e) (ReplayFast.packedGroup 6 0x13e0fe804f093611fc25e87890456086473a812518cd07f6027849b08fe14c429a8219044213ec1f484bd24b607f42728c470a6a14cc2808c4489cb14d457143e989f6126c74e8219044233bc003814b03fa076c29883e91ce5126e458847e89232d2c2688b4c88ff013c200842088f313946958bfe88834c8c38343e98a762b9a0f1c12f0c8245649f541d783f61c2428f404f809e14d429b8a66809f013c2aa80330b0a09b40eb879d0b0a11bc3dd8871229d075e0eb81e284c320843e1885883c714d429b8dc5247e35ea0ebc1e3009e11d41f481d70a6a14dc130923f24b6109a130c7370e4a18c414c8da50c4a2d3a0f1c261009e15540f180330b0a1f821f4c0070fd611d429885350a6614dc725855707d248fc2208e1f09362bc4727444188ea392c2ab925b08810fa623a8e4b0aae0fa4220c4970f390fa623a8e4b0aae001c3f585310a6622c46c5849b15e236720f1c131025e078c2ab86590f610986258849908fd013e0278e49009e354c0278dc50c5211bc2c28df083c714d4299812b026212442ab404f8a6e14d491f8d370a6e14d491f841f1b16013c23a84af0b0600fc1fd881910e2365423785bb1af5013e29b8535247e365420f8d8b03c6013c2b3814b1c96001c0eb85570fd634dc6d284950882010431189511b21078e027856b0a6a14dc3ce858104c2078c91f841f1b161a84256888d1a6d098629a85330c7e19042ab91c10f61078e6a9825b1b1a017c3ce8581009e15b42b585690ace11bc0f187e7000e11d43f5804508f211042ab8e4707d21ed42e78daf016200ac09d82610f611f9e6a9879d007a1604580826c83c721bc2c0846f229d013e0f18d53009e1ec42c2825b152e155c1f481e308de2a646d787e70fd61e5c72385cf151611d418b879d0c7e1ed465747e7809e1ec43f3842d0b0a2a5c2ab8007007225d254cc04f0f62161454b855703c6363402f82631516001c23a87eb008a04ec058802b07d635d470f4a8b809e1ec454b85570fce10b401e858512eb09b43e0879b12c704c45664891894a1992027c1e31b1a017c39b822b044e1ccc17a804f069a0a4416f896302960c6a130c2611121258e6a9858504c211bc00384750fd6392c2ab864711234c1472383e704d61ee43da85c905763962027c1e31b1a0a4c94b8d53009e00f42378e491b8a218e2c28c9b0b75013e23787370456001c3f58d530b0a371416f8e49009e4c142dd8e591c8e21cc43e8bb28fcf078c44847b18a6a14dc3f3447f90c61e72237c47f0b3e1684237879d0d421ccc39286af12c61ec4545837716a111fe399872508de1abc4b1847e91233634149805f112111be2cf85a108de218e74e855688e300f40ac446f90c611bc4b187b10b3e16842a5859b044e088418c831508e225d40a4803d02624f3c01e83eb0e6e08ac0c88555083e011c6c68e1304c60a4c02f92971a1200ac3f580b105bd218e4318d7908e1258e2cf85a112c61e7474e8a990aae125443149638b3e168424b84b112c6155a54cc59f0b423a742ab8499000e22c43f547b18b3e16843d880070fd62a642ab8a9f092a125c43188b10f392a7e2d0859f085a1aa439987250d6e2a7a578c1f90a392a7e113821908fe2a2c9e98b5095331ec44b1ce4b08e92236020924e8fcf37a491f8d7e8f63089c10c814b0356167c2d0842d03261ccc39286b70d5214c429a940d1525155e29a85371b3248fc72645558a6a14dc660923f195510b629a85371bfe48fc6c1404f8a66367c02787e703ae0aec007879d0b0214d429b842d247e354c7238de91b5e096c1f386410b9e156c4388dc50b763922216c00f0f3a15542c084751a6e36446c68d7f1aee096c1f391c90b9e15a423c8d99085a0e246c345558b0214d429b8557247e017c6a98e471bd236bc660825b07ce19042e785548aaf160469b8d911b1a35fc6bb825b07ce018432085cf19561556a0f87b0809f1f9c0eb8475000e003c299859b0aae15542d0859f08e21e743f58d9f111a258c6c68d7f2392013c0308cab0066500c3dc82bb1aee02ac3b481351c9636624b1c00f0a6a14dc91f82bb0b3e37a42998d9f111a154c2a88daf0156384c1c482ab27d2455c3dc88868fd714d429b8ce28fcf0c4c23a44718a6a14dc54c41d788ea001c00785331c9611c46ae8cdf1b3e496c54f8d571a9e35842c1849b03ae0fd23e3c22b05c111c6238847506324dc2238c96308e211d4007925b0b0a392c4318e2d1b160c646fe83171bca191c09a832705fa1f8c3f387c70f7e09dc000826c88e311d4725896308e2496c71644718a6e14d491f89630fd611d4003847124b637f492d8e1f0a66367c711800f153e38cc27285350a661aa425e8c8892c711dc00747eb863211d6003800f19b233ec3f58d2f08ea16144b18cfd1a25258e2c9912688eb34cc23a8533000e33643f58d2f1b3e345c1f3800f19f6161412d89751a32258c2ad88711a0e16ee2c285ba92c714cc0038cd90fd634bc6cf8d170b9e0aec68147eb800e336429985370fd633ec12d8963001e161468c8af112ea34cc23a83e70ab621c43118cf0888314cc29b80b308812bc62e485cb1a2e4c14681496399f6001c66c800f08ee22c468947eba366345a23bc58519f911d629a85330c7e190468f8ced1a1511c692d8cea885b04d432387ea8807015488340099042)))) (q (q (q (ReplayFast.packedGroup 6 0xa6414f8361242d4e6e2ed82bea6f729b41738a48a6e32a6c53482e714894dbe3379224998309fc660536b9f0a4dea186c2670af60c3495851cb8426472a9acca6904622b6a5d0cba105ce306a60bcc1717394d4e1bb829ea67b0ddc99e534f8b560a629a3cc03180211745fc53458abe186a5f9c1b7036a2fca2b8c0eb089115ae2b58570a42f1ce439587370e46485a2ecc5d90879325664a8c2105ce2e9260bcc8b05ce305a927c7390e6e48ce05780ad0459387e70f89b0a42f482c1484c0fa466303a0e0d13d249e00aa048c24502ce0ddc90b81ff012202140df81c10056099c18d533da4a2088c8c54a8389a22a0a98ec21126394ce61809203266b086c1a6532b804605b2994c21d074d4c1626e9304a383084c8e0532782de0d4298bc0f326b14c4e26d8bfaa60b136c60752fb8d861b045ef920d18394b9629793b2a5c3193409e8320a5bb084c108872b0e62196c96dc3190291346e1848d1aa5a309941318267269d1b96398818925a21b941f691ed04c6099c1a852d18c26185c39883f11d4647b41318350a55f191421052ad86ea1f3a951c83510214a261b987cea49f05840d3524b84c60a52740c3631d0148361849312a3c30d341a581850519472e1118126a383088c09251bf84220f7a8d9c6730d6515c62b8861aa32b16a4212518781320a728b8c26304ce0d2a8b5c72b0e461c228b2d3b30d860eb445086f28f3b18543ce516386120e8a8acc7390e6e04dc0b650f99e22467c87c514f8132468289dc1c3240544e604d837712c144d624184f8a1b301240b650cfa47e10a27c2c3f107da13027bbc18906a2459c751c26707e219642bd4ea184264a2274dc37107c13a5e1b883da9d2b0d8c9564e8d860a0d32744c5190e153a0618292ac9cef09941318d189cdf120c28e4e6b84a21522732c3771cc7026c14f4e6181fe08b272cc2371349395604b81229c0b131c70284c08f671fec3d943998d860e62726c5930d5d391e26e8b4483d305440f44e3b8a2e4a42713c4dd1329388e0c483509c3f14e454f4dc7812e371a70cc279052d34e611e823913691bde44086f68f971f2c69c47f3877a1a143f992d49c2f13745ad4e1386020c825eac35b06aa2f52702c183091d37fe13c8df186c20a5a6f7c4dd146937ae180920304360d4219bc171066d1db63bc876c902b1d448ca88149bd3164c68f4de186e234a26edc59f25e1371e07992509b8b00cc8b24dc1881a186a6d7d13f069a36a60a1822c8dc31b843db4da78066500c02b91869b4b06241a74d9d86e21f3a6b1cd630f7121fe33b859890f313dc4f148498b9617ac43c887f22ae1f0c424826c9a73169c69c4d998fb61eec1364d95846a364e1d788a890a7214c40542078072326406341eba2e210c20f4c1e9040e07aa373c72b0e461b9a6c8c1b50d8620a26c6c4b91a69362e91f91b905b5361e64a8aa11923134c6484d83812e22aa6bdc7230e6235ea6bfd0d921a218948674d7b8cea1ac26bbc067051d355e51a8b6109aa2d5a642ca35169e13645ad4a0394062a8464284d91929350e035828c9903019c6ab47c58f8a16f2544c74b0476350a501ca031536135c5444a0389ba136c640499f933e136c5014d758c4a43fa6b3cd670c52189c7c24d679ef218947bb4d5f8e461cc435b48298cfe05c48e247cb8f9620a48c64d5786820a3a6a9cd570c4e354a6abd0030c523fd26a9c6251fe5350e9ba93b107a534de35290049a5f205c3b5840a8d8b1b142184d2b8446047a694c25307c1347e39187310d5d032e13c834e818f032c00180c6914746fc4514d1b83860e8a68cc0f105b5345e16c861a9a2b091c0934d0f848e07ea685c55127bd34262d085bd10de21d48a4881f22b60fe2683cd5f07f132be2e48cae9a070ba42de4cff837e0522388c2630e21115e8dc845699eb162c6d343b78c8e0eda678d3ab267133be8f6939e99c714e49b54ccf85d24b92660c575227532be2c49138882b1a3c20a4cab8b06385a416c57f1059323e01d83f8991b00e46844b758afe2dd2641c03d22c531fe2c18e968f2b11843ca4c7d846e323a547c74f25451f8654787e098f700dc68d489d8afe22725d9c57f176531de1df93fa98eb0bac9a94c71847e4b72633c241255d24ee2c8893a84ff061413f4c658d1e4ea21cdc3ad07352ffe11a92e097c7092c98b4b01846e4b6a4b0c251234908161e08204902b1d4440a49498eb2493249dc04107f12436108821d024923ee49d88fb12920ea448648fb87560ebc47d493b927625841d688fc8037006400d922e95e7160c4514acd93ae2fa422f8be283fb12940fe4a9f9672117c5a04a9d8b1a0fea54cc4eb087d10562bb8575228200ac20a84c695171a5c9a2424984920f7a19bc67f066d299e1568db0943f14549684985816202b416f44498a7a4d1c2244981838a13d24bac24b0a8523be032822c84ff09fc1a7444b81d6181c22542758b4209d2476c8ed11de15ea446c235047e08ec4c547eb8d36506a3f3c98109a626123f0d135153a44d42678c8c8f63178405d8517087d1e76308857a8e0f1cac8a6455781ca118430084488aab193c33c44e58ea61aba24ec53326790e063af838089370954092448b86f606aa23fc499096212bc7228e9d1c590fa62228c328457287c24541fd807a1272027c47f1d3a07f402787891cf5) (ReplayFast.packedGroup 6 0x270e26e93f29193183430586090e56269416282bd0bee09945c1835313862a6c4648a490af619fc9068309074606cc5d289d1077a1cac2ff823902e227ec5c28c1d18164bec29582a693a3308c1728ba693871d249d8939b09ba4da429e8865102623964728a5e937b4fcc2d18e271332136c4fe49a586c2307a4c5c50f251921e696987f911424e8c27d850710f125664c589a5075a2752493c5a3124e471c1f2898f12b226f48e384db173526f68e384db272525664ac85a3124e471c1f2898f09b627fa4acc5a3124e471c1f2898f09b6270c4ef49278b461c8c74b8b9e883719bc1904085937a106a013ce650e46009c9498084924b292c1728a6e810b1c8c0138249010a168c4928a69170e2662492c5a3004e036406880850e460924464892506c2501a492c5a3010a1c8c01382491192268c50386090c1a467c06880d90e5617fc89a8927057617e42fb936117060d4c4ac8089124a48bc0158163037e0c2c190864d09f24b7428d81fe924b255c172892492b32a6c4f289f9142227444ec823b0a5e19fc1d593b31012305a493d1350b460214391802704922324503860b0112034406c925313a608442b293cd00552326464892705ca256289ac299242e01ac2144a9b8e962a6a5dec0e501c62e62524cbbd05ca2db24d1ca49141d08be02180da804f1c8c74b85a3045e281c04289a3116e00946c4939f0086036c013936f281e1c8c11c91350c6650642a085e5017e13ec56b8c0717b21cfc95054198e46150417285e5017e2ae427d874b05ca08e45cb92a116e544d660089fb85ca2e424d1d3fb045f168c1178a070bf20afc058940f275126464f181b7134908bea0c8a070b4600946c4940f273e010c06d8633004e02bc98b922f045e27ca4c5c3ab075e268a117c5e50c1218348cf80bf0a9208bc391854109f627d439f89fb13164a844c849fb8e56136c26a8523226a27eaa0cc0850b4627baa07cd890e564e7c02180db016202bc1d25253a80e0d8439c8737057e09949d481c3279a00ac8e98299269e494a9fed39317372e6c608537b86c237c4140857b060a4dea9e7c23b04622692503ca07279d2eae5c482e517552e6e1728b9a940f1c8c74b8a06a79f4f3c3918e969cc7398c4ef53cf8b46503a731c9ff13870b9c4e148bd8ba217f2042c7231d2e22f47318084a737117c5c582e517f122f61bb8085810a4ff426e88b7947e0b9452f4085810a4ff42d18731117a35f498b829f052e2e0c04d804327360344660922f09ba22da9cdc53904b2331c06d924f068a4dee0b6831a917b0ddc9fe85a31c4d0216a0c8d7d0b461c8c9e792b5117a4dec06c80d1048a44f49cd808502ca06aa9cdc0d91afa034489e87390e6e4e6a9bdd3cf0b46026c9bd541986ee4f3e3918e97279d50362e8940b8bf615eaa03cd7d0e624eb45c1c29f052e017c90b49bd97060bac4de53cf8b464ff426e83e4a7374e6c903829d003e1c426d4cda90055494e39c8737279e494c148540589f214729fec7231d2e4fce9f993fb972a0b9460253f38b4627ca9b7c72b26de17e4373922ea73703440b29206a66b10345454bbf828e123a5c1cb83177d44a69f982be984f059c1914c25940e503a60fc72b0e623066180933507452e2661382e91711274e39589d2973f263c1f284dd133528362318c0293a74e6c506441b939a106c4e94a3985ca28e25c1c2e916d12396172823f182e285c1d78a4a91b3239417288d896df0844291854694d7232c17388be82731ce439587370e461cc415f870904ca19bc3ce85db027126f61728b6e88370b9c4de406d883601b2506c2bf04ca396c68d857a940f50544f0cc0305ca2e4a4e3c9db05ce27024e2ca0713c227124cdc99b138d281e50382e905ca30624cdc99b05d629aa503cb8305d62e7a4e3c9c7141927864f082e7140d2e965348b8785ca2912524cba505ca30824f3ca6d05ca29224cdcc1f05ca2e8a4c7c98f133630941728ba8933744a45c3498f93ce284a1f2c99b07ca264c173898e94d70ba45c2499b94d6266c1728a46938f271c17389e493cf44a44f34d55831635529f9c0b101b5009600c802501b54dee9cf8d89802636229b8c16303f54d1608d8da925614cf606791c0a62f17dc3194a9b8e7e308a2d1c0991535016602c85a2a19f164c2fe4de18cde0c1418e4da98e721cdc09f8da89b0f0acc05e4c9584aa03cc0924c918e9e0f4a645c0b7275124be4c3895f05ce24ba60bc74b07a515ae1f6856a95371c8c8e78a9b182e17dc091808d2396033c14c8c8b04c61cc47c284c5245e121c20a4c8b853218348674bdf95b62f7c1d68c22959f0eac5674c17953617449a7861b262e09548e5933d0e62463c5214ba1827a05b2199c17106652a6e3918de12396023439192690c664cf43988a43098e10349a283ff08552a466c38ba115222a6a5d0c4dd09aa322a521ca431742305c9b88a9189a22a425d0ca43192a32449bd4a439742305c9b884d114ca0b9c5214c1789ba135460b4ba1992a4dec2698ba0a1db16a420e50eba1da189487553e985ce2e522b5c3ef0ad603cc22a53e58a4a13da9eec72b07464ea2529ca5306ae29aa5eacbd527c94b7618592dca79f019c90b53cd8e560afc9be93a8a763090c11b823d14354eb613f9382a753176c15c4d2b842634aa9bdd37b15414d162ae9344a73f)) (q (ReplayFast.packedGroup 6 0x185c09c808f0106249c46082af0579186e3988a070e0a17ec09c808f0e4649a404b85d10c3625cc923842092e71034a0e461b8e62281c39192690272025c30d86459516507230dc41f0b520fb4041872324d2191430d8577060a4a7454346e58bf604e4047872324d2025c208872b0e1619bc33983ff070a10842fd85d107da16a4322940d081a25ca322c5a90c8a1b9430d4a29945248f425784951f01322e25484a7220123ce26c88f2984701148ac4c2180be29a260fc1cb074922562c6803f097222543344c1d945613645964c0f97362d0a605c83b10f617b258cc35716312fde12a91c2823f03c408f4bf587522fa25d5cbab07092c4e15683a4954f2c4c1d48aa6947728ec5984b1b946a28ac1738a2695ff2c5457f82e71635222e44589dc977f0c0491a4b55899e2d523f0c7e1145e2d4426e8b4c977b16ac68b4bab862a0d425d2ca2d16520d5458b4b9f968a2ca41ab8b1697372d0422e8b3893a74a04445c88b13a52e6624c84ab223d2e2625884a9092e3df25c3c7390e6e05048ff41398272048a1eec25307b92e1613282be82732bec373813915f645aa5c1c32316ff4ffc2154919945248f424a8ffe91a7234c48c84d312352dde18a93dd057d108e5168b4506b62ca209cc66f084604e25b4c131094648a209cc2bf0bb6099406a83ff232a15ea010c5ab057e0b64010813895fb34d47604afba64610aa56ac32313a20c72569c32306760c8254dc58f21392a1e39587310c3247b48768e6f0cb52a162c4858320052a0e2c2858b0b22442a534c5ab0519298e02089be94c345d42c7859120f9295e2fd86e6949b29347578eb309423ad2526ca4d0972128c76e4a4d9db2129476b46678c82199a525d07d09623d12524c0491741290618c81a894772d6c1738b0a9473051c1904a238e561c8c38486e70cde48ba4f3c3a913cd281e33984e492e71f844b9497b8e461cc48d9497392f625dc268897293c7099c6d448bf807e12e48da46598cb22efa386c0a527b5184e2c48fea84c33b5487a8fdd21be00d41308af28823184c20886328c271c8c208872b13c6184c30c8e77058a22fc38680d7233e0fc404c91a1263a50124f1c099140d248e49189e2940f10442b586e7140d285e1ad8a7894231cac391870c940f4d3c09c49ff8dce04e24fec74f24de4a0a4fdc501187527e66078c2093cf06d41d949cda60a27324f1d3b126b1277e26c8a1c93ab090c11d88f0882310444ea8099232d27763a783d6939b273453449d986ae0d6c52749d5882239dc30b80d5019e0aec68c827b1182026421149d38e9e18aa208c5f90821274609d816c92bf257c26e88e08823174404c934f0c364e7c2088428939b135c53149c38f5a07824dfc5a125e126f64459280934b2e8432d49a38e2a0e724c8ca83150d253e1b09171031236947468a84924f1ce439b92b1023a4d1409b832088470fb41f58422924b0abc06782c092474ec411d82351445239647283ab075e2b4a472cbf507522bea471c2ad061248d246fc3110641236615682be91ab185c45f866f2819232616c829491831cac398802b281a19bc1858321027a196a45fc72b0e461c24373866f23d92006580880125a5169e0e493e480b3169c02c48b7a6be3172450c8a107560ebc56a48a195fa0ea45fb48298b5237023d9c7390e6e176c15c8c8b016a08b239fcbab05d62e2234ec09b0529168e1388296804f3994391802725261c8c01382490d3a22dc39180270492168c3d9873f13461c8c12493048f671a741728b910e7f1a743918027049213749fd469d8b4626542d1860593e613744f74027804e181449385f90589181641487b30c0a249c306860b0c12009c39185ff0e623a5c98b892513ce1cfc460852f01ca238c11986330bca236446a88bf1b2e0eec36181b511be0d848b893370af622844648e8d0de21a740b791c491bf249439f85ff11bd235643c88d491c7286c1728a1691bf2e0c1a988c9276619fc51c8a4c9193202447248c194820b9453048bf94ae0b9451d48298f66168c4ca47b38e463a5c3d9882915ae0b9455c48298b46269c3d9c82927e618144938027117e232443c894f004e249c30293f310524c5c45f88c90e7e08c430686090bfe0af446a82b9002a008c9bd87b3077e038c5fc852f17b236445db47b391aa08c43068b7116fe2da446083bb036a14bc07281710f652326118835b05ca0ebc4548809124624843fc931711830af415088d525a62dca45fcc0705ca2e5a43cc265057920a69f98605124e009c2d1931711921cfc41488df118222fc306872b058a0af42f282a10be223544ea8c8b10f1237e2d18027124e4fcc98b88c9105208c41ad88a910121fe415e82a125a6275c01382bd04ca249c98b860511aa235e1f683eb0841235630586090e561c8c2bd83090746084431c48298e7e08c4306860b0c121cac2ff8959075e269445f89bf13ba23044e6857b077e03ac297920d1322278c360882891934fcc2d1899e8c0b1c8c74b89bd0c0a2e944de860513a2249c30693f30b46009c4648731180208e45de83b906b60b9455e8b7717320ebc0da86c30a5e22a44088809041e05c45b68361266d18162d18027124e4fcc4de88c90c1a18743a493b11386249430282e514c2286c52b88e311be117c96f4605942e235446b8a3b14821434302845f0a79) (ReplayFast.packedGroup 6 0x14ac62744c9844613226b2c52d0a52311a6a6cd25248534860e792b899bb312c626865f18711b5e36986d70af5335e306914c99934fa462e4c9f81e611625fbc019005205b242bc0152655214661b865f18691dbe02580b301b5101e41c84070c46160429785290d42119441d883f10f621d49eb4407907216040dc885710a2101c1ff932327fe00b40238cdd19ae327c35084b103221dbc03c800d27a1101e42b840703724ef2203c85710a24ffc2148cc9017e20e438b852f0a5608242968529080e311c61c8c2d188a2fdc8e38cf313da2ff428a8513021e2b8c62683af2599101e297852b0a5210346188c2b185e33cc2898c370cbe101c61a4cf389623482664c8390a5e14b42548c391d1a30aa605c5d50af5214642b81b9107214b4294925f1a5a1a8425884df10a21f0c1ff802d10b235aa42bc857107216048cd4857907216046a68dbf0c524a0a288c0cd048e0492235c7570a81101e3ae8ed88373101c41c846b0371007e00f816c88d7165423586230c523762235c57d0a5e14a4232883f10ea3972203c1b9107211ac67984071d1616546b28e990dd214ac29492430f82215c2548510880f16546b28c0b1d32490c6b280390b2a3a642be852f0a521ee43e087bd1a4a1dac421883f10fa39a4233810d1992165474c857d0a5e14ac296841f1ca6101420385510aa600342f784810dbe4f9c73f446b83721654605846a98a3208c9124c0b9d3214ac2948dd70c66189c6288c570ac714544ba446b8372012c6b285951d3215942b188391bae18cc313928d01b6375c29785290c4e040423588410f862264693928d0a5a302c6248c330dd2371c8a0840d1d162924261528d8a5e14b405980ad18924a3c619528384d61eec4388e5d8d42170a0dcce5d1a9a15f471c852f0a5236fc3148465037209aa937c6a52329302e29785290c4e302c2324e5d907239742be919b8a5a14a425686a107ea4c2426f4e9f80c2108272ecd8f1ac911ee295852d0c7e11ea721c0432336113c05984ef045a047406d4ddf816600aa6b8c0b10055334605680b3229920e641c8dde995314bc2968b39107b103459e48399d3e20e466888410f86500c6b848399d3e377c41c876b107a390c654841f1cb932a6297852d1951377e74f852f0a5211943148ddea4b304f401552578ec2150241ecd8f1ae106e641e87bc8153455c05482ab03721da2929c64705f948f63ac83daa44b172421852178a1a0ebc633481584862052906c3c50d1a1cea8f7c5f32565335605d8cd4a38709442a1512da25a0a428d9c693098d46562c793c281f303e414751758be245d421e46558caa194439d4d019a0217c48bac0f505bd36666cc82eea2b308c41198994a26b192c324873aa23f058c0b59240a1eb03ac92b50df8d121a1c2bd508f8bea502a7eec379053d3e063af837523dd3df630084610c553b0611f8ec09dbb09543b283e086df0dbc94c4ed98d161aba76bc68b1dab10348c7822308b13b0693f81189d670bac4ee4eaf8ec218da746c40d08513a0621a845a9cdf10349ae4e6386b6464a71dc66b09c901f634584c680f701f4000807a961b1d742a049ab93562c344db82e51665389e84b84a720f937069fe8e629b5316b439d49ab9b520bac17389aa9b532c0c17489ae9b4b4eac015924100be0b8259acb3513720bac5b042e384c60b8a6c8c23f07a9350e93f811682a700f40a94d4186460c6c32783109a3711849544d0fa0ee423c2518f4898cb085410e80d71a1e4dc40b5937e98471c7c39486ae956344bc831438f8e561c7c31a404f809e003a0aec25102af1d7431c407582160e3c03a400582ba00140ab4011802209a24d6cab10e9e0bac4dd89ad12b24e8a558cb37177a2c7c3a093a2954b2a9455882e71555307e5de8aa987562aa25efc5950bf915ae1f6856a977b2aac59b83ad163d23964728bde97572c3c1738b3483fb163c0fe4b778566307a542c5db1779292e2c88a84949307e452446138bca184a4ffc239279d278e3ac8e9693231a44746433786b20cda220c8b1088125fe3ae926892f71a4474048f58daa346a476c6cf1c75230634b8da48dcf16c46a143dd8306319209cc1311a81008609c802107ba023c37383fe8b570b9c582402187ba0084162456b8b5215ea010c3dd0272008404180970236047406b82bf1846099418d856b268910468bb83f487bb04e42fd808f07fe10842d583dd0cde0fb42d4940d082221e22d5c139011e17ec1ee83ff0cde098c2d5940d0ad70fb421044118bf204e40478083012e0084208811b023a033c06b82bb1846496418d856b13c50f76391926900420c8c9ff831d04ce17e4208813912f6174404b83dd08420fb42d488c1281a20a46f088ab14861f9e82e8fad209e12b469a461b8d4a1aa484d4021882204e4010860f18424c043958731012e17e491282bf058a19cc5d580b104362dda30ac6150fce23d230ac61511e213544bf461589ba1344476415582aa2642010c61b004218642b586150c3227fa0c4ca4b095a12bc7a640218272020c04b861b08221cac391873123aa1b9c01087090ce62eac1c2818921da108445882c4950f2a1c5564d1798062fac1d48ae8950f2c841d48b2891c7238c8f64927833a08b230dd1d50c351b967db8d3520e5186e3728139012e10443988a070c360e12460ce7701e2))) (q (q (ReplayFast.packedGroup 6 0x24445e04a93952636f2176c3c3078a4fbc18b8d511c52390431d849724dd0a966de8d4b1c220f0c1e383c1054a36b465685d70576388415c8ce9014e00e41768a951bf20f2c5778b7085db00e41e18217078e0f04688922703b209a455b8ab507560bb456182eb0bf22afa54ac3131bc633a401c8dbd04d21ee48a4812915f22a5418c86411c812be601c8aef84d22a4c176c7bd0fba1f043c582ed0752030a54ac07705fe003413a8e36854b01dc6a583c3078a0f1c15082bd017e03a40998de307122d9c1938df9063239042c7864104d61ee48ab81290fca0a92549c10f1c492a0603b82c91b5921361b19298908b423c38447138b9617ba2bacae11886143461e440b9ac2003c2c2840b1cea18a46e9440b9b1e38cc23785bd10de21dc3b587c304da500c000803d198a348c20f8e4b1c9e39ec25e840a8a2b118461841c983920522277cd6304d9113e0e2824b0a2a07fa1f8c68b09810fae1e386170e7508369178636841331948fa41b987e221342b18967037213bc2cb91c707d61c5c297820d04121c4c2968a8118122bbc422844f04a215d2540c1b909de165c1f8884d07fe00541f58a810c7215d4390871f0ade193421e8dc6950306e41f8884d0ac6259c8e383eb0cba1c5c297820d04121c4c1288a9289df13bc426c3eb185d13be54081b907e2259c8e383eb0cba1c5c297820d04121c4c277884c95030fac29783f10ac62b7a422c3f112ce471c1f581b90cba1c5c297820d04121c4c2968c0918da2a044228c62889f31b4631865d0a1e21141d78a8102ba31ac4bd844f06ae2f3a549c84d15bd259e3ab85130a8121365fc8c3714e2211461545758c72150c0ab87010cf114fe0e68e308a4f010c6ef44f7848a06a2264c6d707de13da1f8cdd907d70fc420c83ea89871d6c3aa867887d735941f887570eba0fac0dc852d0986132433c8c390b2e2554277c4210856026c65444c989860fc43ae852d189511ee12a854287d70fac2648c44889f1bcc9658c1687d7113c1f8871f037219341f584f504361c842968529098a311a227c3f10e3e06e432683eb09ea08442a143eb89920fac6b24435a5960f521f5c4c907e206e438084fb0e4614b43b087650a2a0fac9ae845901e627146268c490372197438b82090e2614b45718bfd075e0f5496591e487d715bc2b083f103721c043b085fd0eba14fc3b284c90c9a15dc2ba87270e461c7c293852d089e45342778435045a11ec89e8169012606b41bb842b16ae213429683eb169521360dc852d0c462a4c61c447b8a2a06e432e87170a56083410487130a5a11ec4b3884c9527193492d8d27093239fa1f5c3eb1d06496c24c8d2c89930fc40dc864d0e461c8420684c908b10fc654983f10a5230f2549ca9307e211ea549c63904260854945498189b62a52428c2170c710fc6428926d07e2130c4b3c52d12ab136c53a49538c9619344c048518986359226fc1cf0db60e8a1f8c4c31aca130c0dc865d0e2e14ac10682090e2614b493691c70a824a4c4268c4524da130c296851309be29d426181b90e2e083410487130a5a2b8c32e83f1075e0eb44aa895317ba19d43368db10f3a0ad486f9190909b32245498c1b15f2144c6498845875e0fc241cc68b231d130e0dc840d09861ebe21093bd0851130e2cb8420880f15942bb867887e3143c3d7898a87df0fbc2c98c0a87d738fc24a84a71d0613ac74841b9907206e46b583eb07e2211431c8215109a101c261928e880f21341f588450c72085c10a82131ad60fc40dc852712ce259420388510e621e744bbc4830989214636b873b229a1a3c219857a909b14bc61583eb108a35ac2a0851307e220e42978ed910a12116422852f18560fac42287570eba20e42978850908b0fc420cc7230e423b52203c5690ada10646eb43f187d614b41f884070eba312a203c52f0a5a30b42968c3907d618e412882151ad64a4c93491c7080e06e441c852d108a39a4715915d229a18344e2820d041214b45fe8ae314ea0ebc5ff9307131521161f58d6b0a82144c26fc52d18990fc61f58d6b037220e4297852d07e211ec32f84df0a8218e4289821518da130c8a644df907211ec32f83eb0a5a1d5c62644c399e638aa23dc52d18710fc634d83eb1ad620e429687230a82144c66e43eb8a5a14a46ec847b1bb220e46b583eb07e238ac74543f19bb214b429484df07e23764294852d09850fc66ec8d6b037214b429483f1108a3764296852908f7103462343eb9bb235ac0dc852d0a523a3423d84df07d614b4294884598e6120c4bb8dd688f737642038e8d107211ec42244c38986311a422c52d0a5210a426fc40d18e511ee297852d0a52107c9ae8e531cfe11ec4228825109a10148c684df0b36368435292970526382a746c8390372101c734d25f1cd13a2e22984550e62088c8c78d649cd312c46934d1d8e46114a679c3ff009a12a467984eb0962125c68e4e31839200aa715c4ad0952125c71884eb1c5539761bd81ac9bb314a42978c309baf1e7422984590866088c8d9857a9b8f4e64262444f843a113c27c44c389861304111873108b130be2978c2e9b7f4c1c1e94d6b9ad63116295852d188935ae2978d6b1b7e1034617c52b185d36fe297852b1b7e18e439087231b8e131a6dfc52f0a56084c10a84c70e6236fa6e3c2231b7f11646174d6b8a52) (ReplayFast.packedGroup 6 0x1eec135857d15064f8426442ef85de0bcc163810f1c1e3c4481080b11c3a40ea1c5c3cb083e1a9488690fd00c20fb413383171ed600f40c993a10f821efc3de879b0fee1f744b1835d05e644143c6810f028e40847888e1d008635c481d42fb8a2a107c34d86a9217e1a8486482fb062e3f2c7a8803d2742218c3e087bd0aa2154c43e813921820e2c2c98b75218d0e2e9d087bd10fa1ee48ab841f217e00f4431859b1526193c13383ed0af60e2c274903923ba45f485e85d5218d13a620f90bf0c9e00f4431859b27421ef443e826707da15ec1c585a120362a4c17a8dfd01860e1c9f78347206a45f486385d30ba21cec37f85548717487c2eb90bd1766431a09cc49902710bee354841f1f962a4c4fc85b104e2098c84f86a121921a7c35390bf0a2a0fb418d90b304d61ee43de87bb22ae04a442187dd10fa21c42dd85510aa61674274903907163c2c0878b7505e60bc486382c70b26175c3738e0f0af6026c04c83250cde267c1d582fa89d30e243f282aa8717011420f8df71bf642fc03083ed016200ac4d6812b21820bf417f838b071a0aec43387f3218e201c9e38481176617a489984e893f3107c35490bf203616847e58a931b3616ea4e3d23d07b60f648f9871f0ec6084456583a3176a0eb45eb4437886e45323c6c32506ae383c16382ee8a2b107c28a878d21fa1aa485f478d8a2a187434d878d0c4a1a8435490d121a63f3465584a727921c14866478d8a2a363c7f94515883e18a428a8fd31b1e43123b3c4951a6914563138629083e1d9c88586a5221a187434d851509ae4f2437f87050a820f6c86e83cb268e10344fc4515883e18a43b3862722161a94886861d0d363504884853b083e18a4352910d0d360fb43c68b41013602643f589ef081a14523c6c6290c4e442c8e385930c3a352c8e185430ed217f4211821504aa15bc4e347678d4a18a430e869b07da1e346968d35200a164c6a090010a76352c3b485fd0ade1d9c8e391c30a86108c10a8255138f33bca0a89c68ecf1a9480285930bfa174c2eb853b0d36316c7ed8d4d0ece4e541ec91f30fd608441298ae7081a0e941d68acc9a9b3f6c1ed83cb1801352e37f85411879350638293c89a5b125425784a71a5a363c8024d2da7921c147c193c9247a1bfc382854121e244741e59131081a4d1a3c6cd8f1aa51e0e01d80a5018a1e0c3c6915710420aa42a683f890d71b9c3e8926122e648fa002c86b0009349e2b785610cde17f2691c35f2729346e4bf815d0139344630690ec99eb1d74679c68b0d6d33a684684ad20e5337607882e099b703cc66b4cc58d16131265dc75b1135171e0be8d76879f4954002432d8d2e388a195c4eb0cb10b362068c9e854b0ac489140a1a4861ef43ee87c10f161ee48a4858b0072043c3138207018a0bc417982a50016028405182cd046a0f3c2a885c704ee0cac19691c4995316846ad45ef80aa36022eec5ef247d10ee21f843b19b513b62ee84ed087d10ee66a92610875042608487c09913193463ec4eb091d0dae128817d06d64f4a1b7c68d06dd2aee0b88abb066d0df61be939491170d54173888a98f706d41d681e698f326ec1758b369093162c1648627109131ce45881fa98db496c0614a578592282a4e9c4eb2775238e29a92f88fa715842fe468385d611844e9468194ae238a2c3c7f90a1a1b0c0da92d3075a4ecc9d1858718fa1a0434187d298d718fc09893e2963f2f5455049ad808a4962453c9ad114e204c6488b37135e2c7c9048b3098d312ac2548f4c98cb29e4631cc6914e1311610b8225035130be10d83a2985b039468d4c0b8d220c141a84c098ebe0dfc1ed4bdd86ea0f6a5e7c76307b52f0636a9162975f1d8c6944b79a71a0ce25b8c37516cf19cc35a436986d22be634686b695df3d4c25190c69503162c5404ac5826a494a561c4a11a692ade2ea843e8b572ca42d58b42956b19649dd831c952b3e14262822d027a4dfa549c5910b0a4312546c3ff083e15847024a81807235324c0ca81099a2602540cc7909aa2a324aaca8112aa312c2678a7c92ab13344aa4a8194e630e426a8c4092230e1418d47698ae615942fe42e384ca0b8a2f7d1670fa10f9e1e387610c1e1cea176c3030691077e04d81ac81870bb40748de31b7a077c5408dad018638f41e187390e4e0f1c71b86310c4a2de41c48e1085db077c061939083bf352c6de81df19d20f1c1e18cad1c42030c71e85c9054a189471b42a58b1628f492141df818638f41e383c3195a38842e480bf1c22352c09981df1b7a030c71e858b04d61ef443e83c3078233d42f782e70dde38bc0fc93f915ad077e6a58e11018638f42c5826b0f7a21f41e383c3195a38842e48e510bdd030e7088dbd07860f1c1528a810bae0aec15c8ce903be352c01c807704d21ee43e0879b0f160bb46f180c307ce074442b818b034632ec02a807487cf352c01c83c707862a046568e21014e032212ec5a10b79030e1e383c3150232b471080a707ce01dc12e8217078a0f04688922703b204bc061876905ca09cc56242ed87860f149f78315062638a47208c7b1a21077e1e183c71b7a0a9454085d70572008c15d8ce9078a35046de80771a9600e47088df904d21f043c583cb07860f1c5408cad1c42029c1e283c11526030c0ef8e2f05da378c1938baf00ee0f141e082f5064e)) (q (ReplayFast.packedGroup 6 0x15642e28fdf19aa33848cf8b4309c63f8c221809b090246f423240c7821e11b406393df176617b429c853b099607442ac8fdf0dbe3f9428f84e309d612047f142078fee20647cc887104b907763198c3e8143206443885bd0b4207747cc40038142081c2c184690c52207c0ee83f50142081c234881f0fee160c67e8629094e000c77a8f9505de34241648fa48007081c25684af092a11a440f80a10b0618a467e87f703ba4734001883d1dce3bec7798edf0b4232249dd85bd1dde138c628886e907b0bbc15f481f814211a431482070b0620f47cc85a10b7a21d440f8c8f1df20bbc7d482c91a1120f60508477040d11a605082070b0620f47fa90290082168442485bd1ab635fc960858308d20fec02184af094e3de488c81a3284121267fa80410b06326a41ec5830c4a11dc7c885a10b7a21bc43a91572292207c2258fa305de323c77847f78c4a160c0ee8c8e8feb02744bf8c848f9b16b4345841c88d3160c6478f16840f028420f8207204643fc2d08469207a0bbc7898fe90b764bbc13744698142107c10390230b4243fc1648fe9150616ec179c86f10ee45243e1915b04d90bbe132806107da010c6b84207840e0284312857f083e0bbc2d085bd10ea21cc41f887d08d209947f082f317663f7a234c0a10c4a081c177857f0b4216f443791572292112c20f8f9e88970b242e5827500160aa2179c41f1fc201841f685271dda45f40878f9f08d2110c2f842ef883e3e3a103c0a10c4a15fc103815504d9081e05086250afe107c01e826b0f7621c42e185bd05de168479986a1063240920aac7bd02aa1eea050c41f08021f3454187f519fa43f48108e351c72442c788810f0c4e028401c9243040e1f043de8d25107e1f7443e846905e20bcc2f6844b254636523fac41f0f9a01841f680430fee00ac13287f48fef02c43fac7f521fa4084885884920751fd65418cfc8f9b107c3fa883d10d6212c04f87f7016202cc7f38d5320063e5c7d38fa114960b2415487cd0bd51fde6a986330fee2e4c5a189f105ca026c6018a7b238e258e26c8c5690d71fd442580b5015a0b0241ec7f5107a03d4425c41f00c20fb47f38495095e3fec7958b85135920f63fa841f00c20fb416d82651fce12542578ffb1e560abc4d647f78132049412985aa8feb18cc20f806107da3f9c6a9900314960fd440d887d0bd645f43fb85c91f4e023c3fa8fec8fef3fcc03083ed0bd645f42e48fa71fda099405d852700563bdc04a810f136d1fd613280bb00551fa67b584b122191f661b99394890f470448684868d1f0fb416e926105b60a9439890ed079649022d3c75b041916762d385208a2b163479b42a58ade0a9200dc21505c1001628a82ef000a006c0498097013601842ce89b70d1e4e544d5468f8d1e1c8c30c8b490fb249b45ad47d989ae117c69a8fcc8d1f0fb4678816102f248840d58b5b042a13441708b570fa20c0c8b9459d85de001400d8097013616746c78fd28b3b18cc2fc85f71cd61a8434d859d1f9a434c6bc93f7219516764d88b41153e134441e401b80361672243c3ed082610342bd868f079613149bf802b0906370c05e43cb87da104c0c184c5090e15ea00dc7d90d3618cc03083ed0fd2006c04c8d7d08fa0a5c3fa89851b4a036c1e5816306351fd631b8721052e16c46be863300c20fb470793ad016602b48a6841d079645ca00dc7e90fb218cc00d800505de018404e87f724760aec3fa8f8d1f3a0b24513880789ba2c2a3fbc3ed04c61b9c3e8860f113626149c547f58082164413687c1103e1fdc1fd47e98fb20014177851500c21fd43f4809c8fef136c26b8a328fd3470431983ed0fd2098c2d886e70fa2183c93e89910bae15ec2c98d8f0b491fd600d800505de02646c78eeb1f9a043c3f9c9ef09ae27aa3f4cd8f1dd63f4c7c687e580761f6e2c185a11a0d1f6600d80950f191e6e4da84dd13191e365a086a789ba28b218fc4132839006e34d80610b3a18cc98d85490ec2084c31b87310ba2182c688847d0bee131404e8ea3008a0c7c00d459d8a2a16722f4cd8f1fa116967e986a11fad167661f84db14f500160028d8f05dd15f632683ee8a9b058c06d44c981a2215a23ec60f004d0f2e2d883ed23de0c141858cf11c1d0d7616282fb81620afa002c6a90009077640c881b02ab21c443e8d0b0b7900160aa86a5000a0c5c80240059e56055417785150d36064c25783231fb6001432783cb200229cc9f093950c6630420aac1551f89001625781dd000a0fda0aacfdb063a0c6c02283cb05de145434d82fb02aa026c23e8ffb092a0d741ac8a7288fb4eec5d091f30ac627321aec4950c8e04d492987e90fc6212c3fa847d09aa0d720aac5b104c60114007806107da1b9c43587d105b245cc89884571ff602ec24a802b27060584390815524d2027217dc3cb052e3e5c19382fb11820d2c9168d5707171c84398863685f7271c58a42ef883e0bec7f382fb083e437420f82fb218a1a9488690fd0a2a1a6c1e5838b21460c6c264910505de09946be8407123a13a62fc82be89930f2c323813509920bcc0878f1109d21ee409482fd064e1e3481044e984d209ac2a68a830b4a0aec81d44c9826a191c3ec87db02521eec17f826904d60e2401c8a8320760aec78842ef883e43f403083ed0c9a26b489893bb039a104c8b982ef0fb6) (q (ReplayFast.packedGroup 6 0xb1c0f18627173606f46458193145d06f687d81bd1fe1121e2fd848683c717743e883250dce0b1c28886270cd619c4866911b222e46dc0f190aa8ce318a48208f190f064422335c4ab0ae9189e3138ee11eca1e0c79d46278c523b8c79e87831ed5176604c86e702aa470448682630b621f4400185d90bba457431383ef0d22193c96d834c8c4f02642ec87d122ce1b9c0788155024a095404b87e10fa20d9435a45d98006026437385d922ba0184011826307da26b42d8857d147117660a380610046098c1f689ad0006026437387d108ae48fc34b83cb0b260c820aac0990fa21b9c131806107da4ac40c081548b334bfc123822d024a033489f453b8ea61ada288c4eb0a3d115e2e885d724f910ee5198b5d04eb136c5a64253945e13745a8400380c20fb4335853b0006023c492853b000603c404c809704a619ac20f80610af209d499f8d1905c243b41588731146e0f2c1c282f38cea166213ac2530b62000c04c8c810a760b140aac0610b62472401180f101320f1c08e849d028210ec8ae85dc814300ac288816c8007189c12980a103460184022809d0526000c0b182530142068c0308045013a0a4c001802313c10286129863301420a4c5a140a185e614ec163841f08ae4cfc0aa80a108ae400c7958fe7095e00fc8e689511042206c7f687df10fa0bc42f5810f0b8a467c77b4155a67e0b1c67e81551ed6442c01e826d0f7a1f7443e82f10bd6043c2e285c921f1055667e85d902aa09b4000803d1e6616843e282748bb3408c3fa8f6c88d34cfc2ec867085e7094c20f84690526271c17947f58b4200f46f342f38a760b1c20f84570fea33f480e90fd0b420bcc2de47f5883e115c0508ff288d30b141298061008602740d1841f08d218cc5a1453b8a76189e6a9841f0c4d14ee1298a2b0006005c31980610fea026c04b853a8feb094c5158003002e18cc0308a35149602743fa8b5b238e25fc1c247f584a628ac3198a4b146a0184001801715261fd41c24a939bde0dd45b04a4b84a60dc45254a8382c60c82525c253013218cc1bc8874946b094c51580030c6628dc51a809906ce0db44c7c9c5131e13541f24a3584a628ac0018a370c6628d45ab836509aa2d8251bc32d028e459a515c2930dcd094e20f89c704a618cc0028c5c924b249401546718be20b722f1c8ab1afe355a234cd5305de06f46b343e18eba4a4a129c3e104a619ac35a809508d2008c2f185b107da19b433a857b05620afa2f1c3ed0ce111a61f080950d6a094c138804f1abe479c03083ed19e2383c234875d24190f864cf83e08b8f263451582eb14690f8612986e71abe01841f0809d01e21ad4138804f23ce1f44906875d14950f8635a825304e2013c6af91e70fa248343ae86e70b6219ac03083ed0126171c90e8cf1027606ac10a85e284a7018414b8003002e346c0018017052e094c20f84570c660184525821504460f8404e80f10fea28ec51b8b1a87c30f840014a4b8bc619ae13180290005178e23485e3149616c43354a4b9abe11a4129841f08ae18cc030800305c226ac00b8a3b012e2c6c3fa8a3789b2354c9d782ee93f3060c662466b9abe1ad41f686e705be178433549e181b60b122f1d1e71abe11a41298a3713c2178c4fc82b10dcd27e631989f8946f18cc20985b105c226ac51d85ed012e134c58d49e19abe4534129863313c227e617085aa93c3018420e86b50fa217748b986751d45258e326848e88d3026c20f84688ce3383c34693ac88d3115c234443781ee10da335c66d0cea15ea22bca8314963fa42bf8fe686d319ac338857a84a7018412982970b6247244f086b523461d7c10a83690d6e383c398868b0d0e115c16f8675243d11a6319896308d2354a4b1cc3f12c629ea4f0c2530136471c20f89c70c66280a4e3cd530c4f2a0c234ccfd05df0bbc3148d7485df43f4313910a84a7094c03083ed05de000c00b802300520274127913d07c305840d542ef8fa20bbc3af836885df1f4412991c70c66018417787210d2e0f84127809d08d22a42177c0610fa2094c17780151a460272177c25305de267e02182c488d30114049899f1afd0bbe03085b123921f44373826307da0274015913f049e454c0d54253a38e0f041f6808f0132094c69487210e461c943af846904c61b9c3e880f123ae49f44c28daf05dd11a604c80970c66000c2348d7f0fc2060c262813d133f359c0c98005146d11a604c84691c2e2d8243ac98f07ca21ae26d8dc0909708540d5484990923d5c2568f62909312bc25890e0907f0b84895873123c643b241ec2eb1659207e89790ea8fef25fc2698a3a8bdb2d5c58482e7165d14ee04e83731355120658782e9137111b626b84cb16b1112e5a082779c8e28b212ec1830989081e86084972191077625784ad1f11031e4f089f08143000c319841f03ba031c12e80a1040e323a12ec495095e3fbc09e8f248143031c05083f9007e097413b8f2d092a04f47fe4277807e000424a84ad04ee04f478d8edf0b4216f4439887d089511a604c80971469112e9ef8bb30b8a338479142779f263c9c7ff85a1027616f47e1886f229209dc19383191f9d097624a84a71ff204f479440c782563fa47f08f8f0b4216f4437887510e6455c8a488430f1620fc43e844b1f3e031c776825d1fca12ac908813d1e41097609593df1766) (ReplayFast.packedGroup 6 0x124251dc4991f7116fe2d085850b7d28e62c885831f7928de6348f48914b42148468f47114a3eda1e8c74523020f424f2c237046a08cc4f246db84ce099436d83a6946b009443c44f389f213cc367852494572d3c41ec83d1365289e339851a93c30de44e3c099053d25de2318cce92a31d6c35749499f6e31fc83946bf90aa4afc457466b8d1a0d3a01ac0350cd51af635f86bd0ab52496394870a8c6b008431a49118a5e0a9a3b6c76d00f1234e0108cdc8eb31d6495a48a788fa18c21ccc2a105ea0e62451c377184d212613890f4907f0d6c6ca481b875a48da153c607054d20568928f690932440a341c6010d05124e2498f668c8f3eb46c7904e840f081c256849521ad04d63238134900f09140fd821b03551fde1c181de8feb1d3c173862c8fe7094498747e18b0a0eda3efcd851b21079611a81b703c91f1e36087450de51f16346938e85ff1a341a54135826a0e2417f914723b9070e0e1839e8def00cc2c58a3d04d91a3e010927c86930c041a583490e5230ba335c8a300f1189e39487088bdb0dcc8f945d98ec63a5a2e3c759237e480a2ccc301063915c610d821303fd122e122816703fd12063e8933e8877189c5a144378e061bf439d43ed8cea1ad2186c763249909d63e289b0848f07ec0e18172828b0c041a840a18396361a00cc50d046e4a52002c75d0d6d000e001800500321d6c31b8915090100660028003028a006405089ab012e25fc2fd85f5140e0fb434588d321bd02860a28b710009006600281450ea60284001806107da4cfc3e684e51c76164c37c8247070247541ef809d042a086400c83eb03c5091e0018145000a0184050933f0f9a139437c85931c761d4c1f682471cee03c424082e0848f122c84791ed0f8e0faa0a2c005014210ec1238437028a31e45b14145814210ec0028247086e122c001806104ea171c0498145267e1f3416e830d0d1d122e335891c828b02840028247086e10ec13a85c7012601841f68265055e44f4015814502c2122a0a2c3c700c220fc17081450e6e357c0d2822c89170854245427580c200140508247267e1f3421d84370006107c0c5809d002e0064021804509020b74170821d042a07ec4ff821502ae0ab4150818b0bca15c439e82750d6a0d4c2cc85d9075e307a2ecc84907a620243fc8b2505d626ca2cccb3316622aac5de850d114d09d611182ad0bae164c3568275069e46e42b48311063515c635786b70cba0d4c2b88c1d166115c62b882eb190915c64da86f71341120639887230ba21abc2c9866d0ad510de00180f108ae0b846f485d8861b1c8c72642478876001400189ab012e2c6c12385d110521fdc2f64247887626ac047806107da0c3412380d723ea2434076937110f200aa186c43b000a26ac4bf8a3b09021d0c04b8b1b047a1004552850d061a2ccc58186030fee2cbc2068b2b08ba15c2186c0a11356025c58d808f000a000c03083ed0fbe0d4c1aa86b515fe164c346834f118216641869171227e10dc20e47df875e26ac4bf8a3b0a1a205426985ed081a303a37bc50d1b260ebc37b880a89032c445b182e7166d10ee00283918ebe2f7213ac3ed08260e4466241bd8ba2174c39d4005800a2d0c21d931b012e2d140de8275146506f65a2843b012e06f221dcb4500c210ec00c8003000a024c5a185f90bee12040de8b4089030fb42a487610426092c31b8541041a1cc468889770a4510ee0028b43168a018404e848108751f1659482e51609120626b8b3a887739ac5a04253a4663982002c00504a6025c8e3843b168a094c04b86a684a7094c2408005238e1f643e2879b05d2201a3e2ca2705d22632129c0050142000c1298759267e01841f685fb0bea252404e87c507be0064022821505c21cc42d490ed281a131475187838c9a0c82129c005014201843c1835f04a51e0e3c18413000a0284001806107da4b643ec809d0032010c02282bd0bae1f143ef84c50e421cc400dc01b07bd1f7e9f783210b260e423e2c21304464e023c1c0a1267e18740018061083a19c62ae91f0800b189c0508005267e000c03083ed012e023c73b8d1901e20abc15d82e10056470439890ed098a28dc09e81471221001630e80a100c20fb44d58bab012e023c58d800509aa17b451b832d04ce4dfc958812504aa137451d40058c3a26ac04b8bab070a0012335c90f05d622ea313cb2905d626c22ecd33f00c20fb40478e771a3203c415782e100561cc41e590ec8b330fb42b685ad069e4cf495e430d86960d3c18691c08a23104c243c6971eed094e99f88c121da107417085ad265d028612987d104c601841f680a101260d8c24383472705028605086e70c1e18dc3b0875b08950286050922b0fa21b9c2d8826300060fb428882d715a6164c69381e28afb19bc9e445118142018404e80430579130e15682bc890f094c3e880a104c601841f6809306c6348c90e800527060e2c59a425380c216c43e886e70142098c00183ed002a03d404e897b06c6078c00285930d6a348c131897b23de2cd20f1d1ed0af6175c16f41bd89ae094a0aac7f313e502f62c9864d0985028603085b123924d441318003083e0fb40808097011e026437387d101e2115c2cc8155121a049412a85d9005633c415787310e46183c30c80bd0bba48fc2be86af0142121c50185dd0a22098c2d8857d0dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241646b89ac8a4f235c293484591ae211236bc8d70dad14fe46b853e841b235c10648fd91ae369247dc8d725fd23e646b90de91ef235c88f48f391ae4af2478c8d723dd238646b8a2291bb235c4a748db91ae4eb20e0c8d70381024646b80908f3b235c3ce408b91ae022a468c8d719e1233e46b937e9197235c67748c791ae4e0a0b2c8d702c9230e46b91ec9177235c99048b991ae4ac245ac8d7163922a646b922e90f3235c891471191ae1c420d8c8d703611b3646b86cc8feb235c89f479591ae44f23b4c8d72281020646b80808057235c015457b91ae15ea3a4c03d0c82465217fc26704c60d9417f470d84ce098c1b1922c8deb1a2c6b746f18e5618da36dc3af1599185630187f487fb01041fe457781624f721cac577072915ce11f8eb287cf14c41f342ed83020bb20dcc1b91b9914ae46b82c705c64902274c0390e190e7e118898a872b1a4466042d18316338a167c4b117310a9e0df9370839f0d5454441c3a4c2362a012c39f0ae6073c012925d03860b8c15382e505d2256a153ca6b05c5070e13282bf0bca0af446181cf004a070c120823f0a55070e13184e92016099481688e11b7602fc0e7802503860a9c3a6874f0a550a9e0e7802512b61d4436d41c385c60b3c0e1839505a20e4c27481cf004a0efc197861512b624dc15386dba4f6260a30ac1cf004a0b8c4bb927b12d113a627485739596073a2b6c0f3229913a60128aa5039e009492e84e88a5749ec4ab44e9839e009417182c724f614ac4cd89ab09d215b41f284dd125d15b601282670ce60de418e452b8a56073c012927b0ada255c3ca890e8adb073c012927b04ce099491a82e304c615b46be829909d20d4c1bc836100de232c4ee880d10221fbc3c985730c2a1b6c4a188c711e231d41c483368db70b8c26e88b508c6215230ac1cf004a0b8c9ab8855119d15ce46d893909ba24d22b6c1cf004a49ec3a782e304ca246c45d824310f20afc05f856c8a57073c012927b123a13a44c188f312f113a60e7826702ce24820e7ca35004a4c440e7445d8eae4b9a198c21306a1073e54f894b039e24041d481c2839f0cc449881c3039e28d4080894b0db6230a0e7c1cf151a0b8c173839f12d5101e93c91ad05a9073e0e784070a56238417182cf05a214a401283bf04ca0e4c19784e908b914ae1218241046e23f436d88b888bb1d443a4874d12b611744c344078662073c1338265004a48d417183bf04c6250c4848935036a238451a82bf0db60e7c2f2895713062a3c11a874f0c060b9c0dc900b059e0cba1cfcaa500490a9e29482e3077e099c131875124f22044404820f0c2a1eda0e7c025039e475451a41cf8386009413282bf0bf2252c0e783a91201073e1718265205a0b9c4b541c384ce09940129235127900962b989151afa0d4c13282bf10f2101c17183bf04ce0d841bb83790de21bd43a283af1282070c47d88d1121623e40e783a1073e05c433f8d9f120e1aec0d9852b054e009448241c38dea0eac0e188dc804b009466d87688de31bc437ac8f71312136c4be46f184ca0afc2f288790e8a24cc4a088a91016251444086f1127e1bd24a2c26704ca1aec36183a111b9250611f823b116a035c468493f8952259246ec8dd128e136c4a049338e8a099415f85e510f202fc13382351b2a204440587ad110224cc378865d0642052c0f081b3036a0e7c49e493384ce099435d86c3074224f2490c37706352386171826704c60994819904305924052465c9d512ae08f447046158cf64c9a2b9c407129515b62f28976880f15b4133831d08ba101a2b6c371122915962f2939088bb3e04133837507022fdc18d43318aee099c2b2857304c615b4196833106c60d9430a433184ce098c19685770aca15cc2b6922d05fe185203ec17f00f90b8e490896f05c639dc22e893f08be2c3c46542e392420b8c73b88c285c70b8c490826304ca4eac16d8723042a0cc41ef890e866324844b782e306621e566be837706f2257a198d3ab04ca098c16d821526c50b8e4b782410a522484584826304ca0b8c4a282eb12e249e43ca93ab05b61cc42ff80dd25a20cc4499497192420b8c4a282eb04ce0994823838920612516587896a85c724844b782e304ce098c13293ab22d20b6c3959329128924fe584826304ca45a44b842e385d60b8a3cac811106a1e4c17591890aae01bc200842885c72c2413282e3127e21e415f80bf0bca1e524b7cb0312422c244b7891b161e260c300852f04ce098c1328e7727560b6c463845d0e621c8c39580dd043a085496883a7126a250c1988e9b12ad0cc61de826704c60994175874f047e411c818900f07260cbe1ca832f06624712587c26304ca45a2462c0e51d81117658189211612231422e88c6918b2c0c4908b0908c611844b7445d88ba2312585c50d24e90b8e1338265073e0e8410e872b05c51a0e11f8682961303f430c82e29607248473b826304ca45a49d58a350e46499c28c876917092bfe0c88c82959b141c3e341c384ce09940e14acb81ae21e2552c26509d12a7e13286db004a0af2549c337271a0e6a546c26320151b6e13291d526021da415f41cf839e1b6a525c26704ca48d2077c047151901fe46b824d01de01fc04592b1262903be46b812324a203bc958468191ae1a02104c8d7041122de45b8c58947b0dc48f94491a462) (ReplayFast.packedGroup 6 0x1e548bd45338a7e13d223ccbd514a62c7a0f5c10f0072326401c8bd283b717240f541318262076c01b84790ee10a8e0248199033e10b429980db03da0a8a317c35506b62f2a0c0c181029118463ad91828b7f36c432c453782c205a4295453586c64ba215bc4130841072e15b81cb25ad14ce012842d0092059406d4531948206ba281c06700c6086227ec21d23622574308845889a71b9c707836d22e512f605b8218896b0de435a448b86c2236a135c2d9275101a62c5826a800f001c034447f800e4c7a23ac007125d11be00388d688db001c4934253800e094a0dec007037910de00384368883001c54a43eb800e0faa21cc0071c8510b600392328817001c32a43f7800e44d21fac00722590fce003916e87d3001c97b4141800e0502165c00711750a8e00391d2845b001c9054227800e1c4209bc007026d0886003873a8433001c11641d788da2d420e9c235075236fc91c415b82b6074c5a684d31695074e26c8b5482b728bc51884cb1465056647c86b28243160410c404fa40619e2007c12d03a6056a003c121000e0484027800f02b2407c66c4159809e05646c7812119f50566245840b0a6614c4578400f83ae0564090804f001e16242c68cfb0916102c0fc848b081635b425a8d72801f013c007812107ea2064438881d112610b423784751ab6351c18c8d730c7e0b2a0ebc15919bd048609083f7009d048640c887103ae0484027800f08de160c2de86291a7d075e6c7804e834f00ec8da41599a6a013a090c04f024234d46ac4121809e0fcc0d384951d3a39ca027c04f0442011c9238221009e107c0ac87250a6a1ccc00786af024239e472481d71ce61a8425e8c4a83af08840ac848b0816392c22081d682431c940ac87330d5e1cdc317800f0a6214dc09086231d4a1a8445b41218442013c39281590e661abc39b862f001e107c29885350a6e2a4462e86a11cbe0fa473887970872048425e8e86844305640d38e45126a003c23785810d420866447866482b3122c20582270a620864299878902b233ac151822115e206aa110c2a303163a743c48e2d009e068c6a78d13026211fc01e84710f320882151c5310a6a5074245840b0a6214cc51342218f7e21640074159800e013c298853502b2507404d850282b31e24007846f0d3613fc6a7404f809e0d4c245840b044e14c429a82190e6614cc0d7941d0a76146a027c15904420a8c66984fd194e1a6c007804f08de16fc97884ff10ee010465187c30e5a32f227ec2270a6214d410c8a4128390a8e65382270a6214d410c82a3194606a4258803d0fd613f4320863f128513f68ca8ca68547329c2c7865d1c96330c31f84970546199444b87c309fa1cb6653848b081611049ff8ca12486333227ecca7197a01044a242a38916102c7258cc30c7e1974653872d0e4a14c429a85330fd6059c28f86df0e120a8c9ff8cbc8443056427e848b0816089c2988535043214cca0e8221035113f627e87250e661d9c23a83190d5d1d9e3b3837906f6064451747678ece35cc74e83191aba126423a47678916102c3b38319034e4b0c22093ff1cf239c467b8a811d491d9e392873308ea06444a386ae89fb1c94399865d0d5d10b66ae8e4b19f5069e23f81a71c8a34cc24a8e4b1d0d069e23f84ad092e211c68941598432089c3b3814b034e32dc6a3882b006610b43be879909fa381c098849902b113f639285310a6a1ccc74e84fc885b00cc49f917f08591d9e3b38d0c928f003c02789419282500a3b3ce4b1c0e351c11387250a6214d410c8733035e507435989470ece37f24a3d2c327fe22c47008e0d19ce2a04701488fa2a2223a110c1670a39075e245840b0e5a1c942988219044214cc0eb4945997a46d466949438a6a14cc6588ced198525068c2893f8066015403c478989161e2420548439332265c268899c8a0714c429a8503092211b62368b5c88f3208c4218478879f00fc1e7493d80724652333c58f0ccd20ae0c88193196d140e298853509222d4227fc03d25e113f6359941c891713ec110882b09fa122c27f44fd8a6214cc27e8c4f18b6140c61e4507a37a29d426c8c3889ff13ec39687250a6214d43858673283913f627f850909fa315227fcc4309fe30ea280c50118b6313c2838ae68a03140457684ff15c91406280850d18a920ae299882b127324e428589fa92732b9427e8ae0926f452452b49358c7e19047168a971bc920ae2988ae70a6220ac61e46878d121a1c39888f1274924ce289926a9263365c50c83ab1435249e00a801d016e02740d28926925f010c98f49218cea19b42bd4487890e12863738a8a8547164402084a1054514f640788850e82180c2319217269a14f431646c18d82141c1e848618482045a371c74d0c59139e28384e68d3f1d749ce453d8bce0ba4301824101c61d3429483bf102220244308793235614f408c811723b20b54371802f014a16843db869f258923be3ca81a880d301a4477491d8e9a4a1248dc245243607ea487c0fb0055214e1b19272838b071428b848a8f03242415a87c90af5170e06c80d10ed1139e0db84e710a6365212dc6cf0e11004612d80108b8318a4088807b0f0221dc2a5c5c30a961702485c03127e9235e2d48da88b4f235c2d341e391ae078a1b4c8d706d1242646b908e920f235c9a148d591ae2352152c8d70549)) (q (ReplayFast.packedGroup 6 0x2f631985f700b21c3405e82bd25e608443b18025259e08343078bc1275102f62ee86330bee17cc012838510860af42488145002601140238421017a3444757941c817b18cc2fb85f30a220adc2439167144e2b4c16b80bd05c505161c280590e1a009404e85cf00b6017c3ba81448e673014603865f17f5177602c85dd083e011c04e805d0716131c3998a2e8bbb2f3c39986330bee17cc30e84231002108455280610dce16c4147923f0f861772400c7330c1a3abc31b841928391f0e8b982851d451c3600a91ba8cb703fc10c446d80560c3e0e3830e872b09149138640869b3ecc7da8f8b1f6e02ac7cd433d816a11b20c0c537109501fe59689b305ca2c1a02cd31b00b201fc3ad8a1880ff01640c0807f004a0cf42f985f70cb50cf619e8180863f0d348b887f48303060403f839500b218cc15d9277063d105e012816511ad06060918181082e17dc2f9805900fe1c3432dc8431d29105e0c0833d80b201fc9cb8e94830301fc1ca805903020c7e250941c830301fc02c8e7724ee48ec3078285055e18cc047890d23820e2c248899b11e223f4970865b06320602136c84110761f0c40c826d26490a1e00e828c80ff18cc03f805904ce17dc2f9884306060c1445c88f111520a1c20b85b280ff016418f8267060601fa18fc2670be60c7c392826700b20c14478831f0bee17cc42191c1069e16c43228058863f01641b2831e828b05140b9431f80b20cec19e85f704ce17cc4218c0b11e222a418f85b2872b01641b080590c6617cc2fb880101aa033c1ca802511e2210c14088f2900318cc02c8d7d1be20a0447891c1132109368b888f280b3016412689c68fcb1a1c6b7463596a22c64596405980b217e431a430f804a0c3c1d2414382860862045ca7914b229fc4008a1c80b318cc02c808b0fca0aec2488a948fcb18cc15d8491004a0e841d28143010622e2045c12300b21f941268baf126e22ac01282bd0566022c1838161063524de12689368fcb18cc4868059071600942fb9265276a093430e8bc111e222a42d98003083e1f9249bc025058a17cc39240598c66016456580d5019e035c554824d175e040415d802524ee2a7c49b88ab0f2a462a49bcfc9217240dc8268a531d9e500c70787b9126e406202ccacb01ae2aa41268baf0c3a040431982bb24ee4ed454f8d83206e40648268059000642d2572c01502e52a964ad87e4953f2a9454f4acda6d65072565caa91caa112a559c02504112aa61268732954b2ef41d783a9164d2a7e5598aa915552a6e0e388b8952b4c741d2460986120e82303d09b1f82404c303907c84b71c3c12d851c861f0ad418783a2849b18cc54a824d057649dc3048429152f383c14c47698ed2131254ac1230c13026412643cb816e0ae2126c6090353093404b91cb004a06a403f402980520f2a304c60926020e12304c0250c110b26345853a80b30b2402c48e391c60882548c36305112a36138807700be4c74281477185261dc24bec8f909c9049647c897d0df20882069d1c1024a0d440768267060600aa066c0cd01a600aa544cfaf1a6a417a304c75b0c1218da540c23507ad29ae0b1816b005525ae0b4816100551826304860b12d510462c484110bd5295e138828b045b01dc11644a189420cb2098c49f026128d69c38aae8d571aac51a4a53a16a3b3c7e48da7217116be1e287f5005608640a18350837b10843e681bd0b5d2906798900d117e404a51ac1bd124128c61808e948a17142c2848ab2927324e46278c3d0a0a2b9a4f3cb41155a142c59d494b8e96279a349c693129528be5a28a2d09aa2cf2513c60f18411f9677e9059209e1f948044a2586060602511ccf91881181e02087da8b9f1fd43ca8384885f15742b48678835305840d444078c0e101a055c5cf0156111421784b694331a341b286b693f724c451247558eaa1c2227fc5a109fd275632b831c8c6b1d5431a49ad807e3c724cdc38b069926662c58a9a932f504c31789d914bd18be31794089317064c0ca8eaa9097088c42543dd882a0f2c1ee461381064a9a2c6c58d0b22184c80341c182d207024c4c905026605024c3c6970915260e39a8225098d25f647c86ae92f31d5431846f191f22542205c40b23fd124638f86f083af12440eb49778b0a054a4b8c843044125be2838c3c92d7248468f45af92421aba171c2c705c60f1c11082e1108616bc14749698c1e0b1c17183c70eb623e4110495f8fa210824adc0030841255e09b82ca929f174c36a857a91c7238c349857a9297104c2d9494788be2fe24a2c9f3132a276c0e789ce92871b642bd4935878e11bc8dc462f8c5e0d645db48438d2a1a442bd43eb9aaa210a1b4c753058e0b8c35583eb06d124be350819114f9249e35586ad044123862eb857a91b70094366882a912f085c11481268d4b225c35486a521ed235e12281fa91773c3487490e31eba04c48734897a1761a8485c487790ee3c32447c82b0e5214ea43bc10f02163b42423c0250eaa2384318482b8ce61fae3a987088f2f087410a81fe8f1307dc0f8821887d30fdc1f483208efb27cc4f5865f13e90c3e187857a8ee31cdc2144767834a067410c473b8676383a39bc3611c1d1cce3ad8d5f0c6d1cb611682908e4b35bc35a859311f11c46183802a8d6704ec01546658dd21bbc836465587860c1c216802a8c83) (ReplayFast.packedGroup 6 0x1272251c0ab004a0024356811b023a020c1e2849d826e22e2055c95b01550506069831a81571ab405581412711069e069802a82831ab405583c10012046c08e808300860d7c06791c713de009439088b90282050e3b4941c81a704fc0a140ab80121ab408d811d010602ac4cd8025117205040d388ab209e034c69a8fac834f009445c8303063502ae3568009019e035c08d811d010601640218385078a00942e788b9043205040e3916701562a1c25140ab870a0f1400486ad023a046c0418025117205048b383030086033c2e7849d00b20aec6cf83210b26069c3f0856d11fa4cec20e80aa8947418c89784a293370f144558db690f3010c0f681f308fd01760048043013a017c02e870d069e21e44cd46ad8012010c3564a398012010c398838b070d06c637c822d036128de54c856f18f9128e53d8c4909aa317222fc4a3235e27c422f8c32945f2ce45a184611361289e8398fb7211a36347a347b388aa114c9ae821504461eca50cc99514f6118c53c49efa39e0e124b8c3c512e127b63a9815893371cc41c3497d91f214ea234c46908252546702941c824b17ec092448189024d7249bc5f51086008421b48fd8dce1082479c2b111e5232e34685a68e931d7457c46ad9d3e0272251c9ef1862118462b44579e8e3edc846904709621d22209ccd509be32b21f7cb951722137451f400980120b1212fcb0516522d0c516825f162d09be5918b2d07562d4a0deccdd0b55034e8278f4109464152004c0090006034c2ca87ae81a7256c004d3d90842104c06981bd001202f46af897f128e09bc012866d07de15b460744138012034c05e81bd0b2619cc20984210eba01846af86b70f9a4fb434f4413817a1ab21bacc3d13d6118c61f426f8826056a0dec0090d6a034a047c9371c4d002606980bd04de002406981bd017a0dd42d580bd008e347c1c38595004a115c04743878e1a232c47e89aa837b256c00441a7804222f2004c0d3017a09bc00441258ea60492004c00901a6165405e8025057a175c047c8f9140e17f2004c0ed01a6347c0de808f010625fc08083650d36470421087d119ba002413285d7041225441898ba110ae069c1c382b892a30d941908189127a33144b7493d84ca051c9f7849b856600aa137c6731221069e24d826f1b1e069c2568fc084df09bc24d4937895a12a483b41a7926e3ba47e081a71f6124de6c78f01127a41f20dec02501a606f433985f50bf625f20dec0bd0ce206f2303ca3b1e39119e7988499202109be6c791fa84db2b4457b83ab15b106f605e82bd037a175c5ef8420837b034c15e80bd06ca483c465870d00c2107c04e802d008a251c07680250bae24840c4860714c209b419083cd05420d941a985fd0ac209bc18882ad0d5a14e43ae81bd0886119c63a8b8c8d5b231c4a346ab98d228dc258909689d31ab4355400980123c047d884e9205d002651c8d8f1dd23e6c01d8009191d208626e8ae6900b186c82c86a120b9200e7e08d8f20f90ec646182e084df24dc220832114c20c441c388051e023ec47a2826f03b21efc40183b0900b363c1fc8ee91e3a20840ec8805076124de49b8f01006e3d1249bcd8f126d251e7db8d8f20e524de01d8ee881a7034c486d1c70895231e5a189b108c62d02302c60513291f8622b927d004217f236ec7ab11a1126e7808fb100721f82220cfaf1b1e417a1a6c6dd045902ae1a68d8f20de41c48069073015640ba076d0791b1e3ef2069c8c701a6011c20f8915168a28b422584d524d2126c59e872101da4daa069c44101a622ac21080030c8d23ce142857a81a7108c46384410c8e000c54580d32839231e4638047013a016c02e8441017a23cc455843b16862d1451689b120a613542308b3d25162ce2479c047013a017c4608a2e918f110405e84230876191a069c255010649a4390849b01e2023c21086e701a5181e46386a10c0d11062258385078a02f401288f3128e24dc15e80450bae17f42ae8595192a09549348721121a470422092ae926f02f44a38911126d251e1e28757004249ac4aa8697086d24de12a8ad306420cfc4aa8a8b00c2023c06948f3870a23cc9158313065a2552499cc61180a0ebc57548f3817a112c49993d911e5241e48385fc926724443ab87050a81244686789078bae0af2479c0bd070a23cc22547d38ade1f4a479c43b0312232c1908a8906020c144aa9167150e158c24748dd951628ba46ac99513e613544f648cb802e484a3f0cfb1208a1f8483a48c7918e0fec8068fb109fe3d12463c5530b4229021fdc58307f5222e2c28d9887f72bd41fd4879804a0934348869511e24e5a425c21303f514f6175853c83c700940f1425f8476097a007c037001d1a06525868090834eac483455f804a2352152c55f05491b5634b88dc8c1300944654535804a21e20e5c6d50c1103d607a81ca82fb05f429a48198eae24ca275c46124e110fe275855f087e008c2b0848e9003025404487df804a00aa116c27104591f0e11987de877f0efc48846bf894a31aa2eec3bd1575097e301888a8153097c0544075806601d2172c2e50d7d14462888a8a8b4f45c4463448793b6251c60042e39c3e2d0215bc1f7056d02f63198059017a010c04e80610bee1eba15bc1f108e905162fb802511e222a42d940bd8c6617dc2f98025017a169c47c866d12a1))) (q (q (ReplayFast.packedGroup 6 0x37042ba865b1f75281605f90d9026521de43b8a04960f2c1c1704b1d804a32b405d846c9637030c69a818e9633114410c40759db63c5484390271fe2015403a43f587ea0a6252dc52f14b52c5e29582da946b09ec0154a09861205ca285ca350a16282254bc0b705790d9e1b38a96962317c415e4b0f9f1634d48064b09a10e3c540858eda8a63089429845458e0a1512583c53725351cfe39f89f496070bac5fd4afd83f2023c1374a89a0be41b42568a8895f308048fb83ca823f095408f4af79d4218e257ac26d15111a0634092e295e30aec0914aef85321cdc213441797a2105c2924add85b21cda0d3c27100ee099416b827b055e069a56cc4dd18c913a633884e927912a4606880d90055059606880d902c907d637c86ff0cde07d2498c27100ee24c2534d35315211cde39b86e682cb09140b288ee8cb734d483b450388aa114c07d8a688683140c1a0865a95a3087410a81fa959b09c403b4aaf96a62d345a789b3165a485c5574acb8a560b7a55dcfdb1a6a4372487c0f7121d153e9e0854e924b1c8449241f5845a24220f7c1f503de0862552caa50a452aa61e1826d018634d46a44aa59b6209b249bc3c50bf624da529c3210b7e28a251cca5314712a663fa8350869b09b42ba8a94851b0d341464a959fb234d486d4a6f955a143c5a34a6594ca2a7c5294a65953e28e251aca35169929766218bfb07562f92529c4a709524382519c17f098a1c845194a43870a29068b3941c947343cc25690da803f004c00f4a338e521cc44714a239b62148a50bc37b0011283e39487310e6a238a3c1c363001116fe2df93ee891f19643c1848e94132d7426d8a3293ab0c045188729074117ae6008bf515cd094e0fb81f104a50fe61fc85ea9237275448d46d78dae13e231bc7270c6d21de43b810f02223a9a502ceff20c6043475f4a0190864a624eac0d901a21e5490344bd816a12f2205c017081509d602c8274937741b483586e920cd01b60c3806c937327544a0479b8f3626e2234c0bb08d126be0fc92aa80db03ec03649a1935e26841d789ba87f345dc1fc49fb9802285c62c49ef95de43524e6ca2326ca136426b8a7c93372734602471196ee1c441d0498b9b120a3212ec31127de09724c4c0d901a2093212cc25912eb10b406d497195c22fec1d48be492b325644fa48fd940223f450284cd141d25be30786dc856b0ad41d2495b84da239426b81bc92830c7465283229263058c11348d18c1e1eac2d3802311a123f626b84cb141123768598d8f1f912286472887909ba06f243cc93113f629bc1d48a5c837b22840de484b94f626542308a709063478c0eb481590860a1494c44ef80aa13ba3afc217044a06ba386c21524911b4e57e8eb68d5b188c2a54669931647a2331d0091d7a3eb48f4894120b1034e0698310826f04dc86c454f8cd2153c33146459efa20c42ab45af847627720dec1bd17c20eb4614457d8afa16ba255c673184620aa249d125102a12ac249450797de301c1d48aec84db141c1368c15075a2f6a2f1cbeb18060eac62f45af8b26230c33c85f50179141e5f8826c894716142d08de6893b127489084991f0d127624b84b11efd115e4ed846117f1106e5dc8d210da60c42208d0fb1b1e3fc21ecc3d90822133426a8a72882329b42678c1287b3306c53284db18190e1e35084fe826b444c81f9111026a42aa124c24912dd0d7e2a88410824b17d409242498a0e311c2678a78837b228456e4141860a106a05ec6ff0df225c2055c61921d9020e10d884a80bb117c6e540098012017405e811d270a017405e80ab0106000c02c81411a3e06f2041c05d0492107c04181410d69020e00480bd02360474041805d06be0c6401293b909390d7e124841f00ba02f44bf800902360474041869b0282347c64f93b900b20d7c1c388b886bf099c1af438780b2034c1afcc0f08ad0ade03b8d051baa13fc69e4249817a01744bf80830012033c08d811d017e009445c898913f2056a05ec0090086027405e805d0ebe09246c440bd8012010c04e806100ba108405e870d0086036c92d93b910f102f605e800900860274030805d00b61c34055869b01b60f840a08d1f070e116422f9089201e3edc27f8f46828319d43d740ab8012010c02f809d023a046c9db82631172034c09b831b0156483c3e8855d0f5d02ae1b2805d8012017408e814107b202ac0a091c70012017420f8043056e033c4f78721004a2b3215bc35f0283002402e811b023a020c055841f00860adc01284a3117216bc0a08059078e16aa0a0c009023a046c0a045cf878a034c9a445af80b200940678385151616bc390873124d2337452144a3801202ac02e811b004a020c45c811d276e04dc069804322960c8215bc00900ba046c08e8083056e266c01288b9028304dc0a042b78156107c46e838480bb0024021809d1b1202ac02e91c70012010c3868025083e09243908acc80bb0024021809d00b6017c38680250156107c15b8a3926d602f44d582db0576128c02e85e2856f0024021809d1b1202ac25180bd13360024021841f056e25d432288ab20a64d548a5880489470024021809d1b1202ac1c28009083e2a2c1e282b712ea5072055c6ad010602ac2e784a3271222ac4ad8009023604746db8137004a22e22e7c0ab00121ab408d811d0106009425183850782) (ReplayFast.packedGroup 6 0x1a9459a8a88893f04ec45583110fce26ac07a82ad04af4aac15e41c1805a06bc0e0809515a90706016829e835f471c0168323004a081c33881af005a49b439382570126021c390825102c200ac48f849f0a7e0fcc45a852b109a26ac40281bd0381127e291854284af2dfc0d641c1973e41320d7c2510d72081c3e98025005a094404d81af02f606b41b589410382247c1598a232431081e3ab82570eae49b4103449d804a021c15183f3152e00aa142c9f305d63172103c49d005a11bc0168757004a0c8c18e828502764ffc36587e70e1628ac2898ab5040d1276016846f004a22ac142c5fb0bea210c99c83231bc22b5442b8909009205cc30b8285266111be1918ad5008a0a7a233c51115161cec2504457a1ce22ec237849f1eb9114662f8461186d10de22b8c0287d3005c02688de879b504418841fd83fa4212092c9f5180e0bac62f402d804a00b49dc8d1f024a009c2ca85fd0bae0a9699182bc81f317f433887d3054a03e40f141319dfe3d0c8309067026241921c3d15d0dce140a0f5cfd91e1e43cc872858f03d50a3e24c84b121dd09a67ae849921cd02ae7a3908d1f6e42241c3900e805b10dc1b180270b2a4c8c48383e9086e062c013859507fe011c0168017002a004c991846d004a0c8405589ab14d228244848b3b244647fc30382690f82119c24e877f137e24fc22840ab8b2a0ffc00a9323079a17d434083ff0026005c19083110ad20a3c02393ef004a2c1c51980ab0f5d10de1f480270b2a4c8c2368437120d11be2939113094a3dd221bc3851c2616541ff8017002a4c8c01285f50282210c56981731212230c34991ff086e290a1f4c46f004e16541ff80470532004c991846d004a0d840138203057a175c5ef86fd0e060fa2237c37708dd1536762810d1e0911be0138595264611bc48345279ef6445424f911a8a2b0bac56b446f804e16541ff8047053211b42fa832108de3a8c274c5b1085111be013846d264616541ff804706c200940098299057a005c19086cb07d21c0c3ab87230bea1ebc593846f12e645d2237c4f122ba24e422f8f75222e3b6c497911a87d309c403b872d045a211416c83e888db4ffc013428985ae0a2222ad0690d4241b2228cecb0d423b1a20ecd8f1a790b7616e82e105762b421dac379142d02862eb83dd076a0c42013c027084101861758732804f10ac04b842b01421c8c013841d034649b404d800300c210342e890cf08be289a030c42b083a026c00180a10e4649b40d281a30316018401390ed08a217443e990cf170e06241ba88a488831cac3988313134910762158009012a0a4c01280a10ba21cc40308027219e1074414843900461da40a38905064110e604a8801055e2c5a20ec027014217448678d1f12a9028621580970141105642b8ba10ed10286050837b082a009c9e4441581420094215809b0006068c04981a5033a062c03083630fa204ae0c48a61161e10e469a8fc11e3a3ef435088bf0a2a2da4914863b1f563ee40958311127a195415e40a1885600241bc8027279210ac004829301420aec16e8027082a107221cd07920fa3ec41c38f44883b10ac004832105760dc41b08a531b822a2420e80d110020c1c52e441d885600241b88dc1057602541b080db15ea2a9448f854109d11056004841189920cf604a854d10010286050842b00120d8414980270fa6025403082bd064224f419e83dd177605ca1eec2b3060e200219ec2bd267e0b8442082af043a0854568833c814310ac013800905260dc404a83dd057a0a84189835308d210440b18801016a02848a68875128e200c220877d0e66178c63a865a88230dc42088803088224cc35080ec88230dc443a43dd857a009499f82e110820abc47b821d042a04f419ec02500c219c4680841d0ed21c84394863909f2117c2ce893908210c3e487852708a9009e0138420813332542b688191b3d009e2158027142e0de40134029895a030a013c42b00c217d42fd8097004a009c3ab927b0a8218e493686fd0426085410b800908de0a4c04a8909087200a415d8a05013100a615e8029013320a44aa40978132025c00440278bf617d401280270ad616a439c8731085601841878009033a0694049833d249e036c1ee88fb16324aba19ec42b0bf617d4013830f0012024c15e80250ad616a439c872b00c20cf4014846d27510c3e2fd85f5004a15ac2d4842b00c20a4c04a809b082a0aec502830e882b0af4014830f90525072014c73101560abc0148414804f0094013830f1baa372c9aa845f0d42103c6ee866f12110c3e012842b004e01844af8009034606740d28093061e10b406d88fb03fe1c140c48b3a861f10ac4af80090126009c3668061004a17ec18788e292bf2c7421548e388be251a366c2930f06257a013c42b00060a4c5978757000601842fa85fb012a49ec31c8541004a084c10a82170872238c013443980c217d42fd86cd061e10e48a640278b5228140134b2f8856000c58ec09b1399238e39880270ad60abc1ee80aa8d9b1bf438188e308de4aba187c2bd081e4cfc3668b1d229a03dc487830f02e52cb63ab926a965714bc9b94b278e6e0a62592cc9708c231ba591c3c3153d2c7e024837702d9281616e8b1703861cc401444378eae0f1c1d88437042a151a32dcb8b08c22e4a274ccc7140a009486c84e914a6)) (q (ReplayFast.packedGroup 6 0x3440998801061604fc4788253081e10820aad3ef057a05cc6568023083504ee2fb83ff025728a4292834c80ff04c42ce857d001239ac049808700fe0c74191813b068e04ac39a93f1106104ae04982a3069e127203fc1310012021c0498025034a068c0ce832100fe0a9c183849b057901fe09883cb0012068c19093ef010e024c2ce8e6b0afa04ac03f4145847e49fc089412b801200942f985f7078e07aa03fc3cb0012068c19093ef033a0694186818b004a4ed40aa922700560c2c03f841f0716051203fc025025628a403f415580120c342fb83ff02a905ae248871082ab28a403f857504da149483341318b3a04c40aa829f1d5e10a43078b2682ab2e0c2ce81310a9208543b092931cd6471c2f985f70afa00941c28155057a498c6c484671d5e344421441558bee471c73583850a92084c3b08eaf041a10a456e8c0a82632e0c2ce857d004a04c40b5837702aa0aec0e5819a82ab05ac1bb81310b3a15f401281a10626059c26f85251272043c0aa41a186420c240cdc8f12446075a0b5c1310b3a0094278829902d60aec0e584e911e105ae2788131098605aa098c59d0bee15f4098830d06ee0d8c0e083e9034201240cd816707fe14944ba8b231c2a29bc55443e98be617dc0128321188a4fbc0f5ca3303ad0706098836306ee167418681c102ce4ffc2928a65069907062ce830d0be617dc2be80250642477c62293ef11ae0fa4519852511fa256c241413195f604c20b5cb27085104c627883710b3a17dc2be8025057a04c40b588a10a4a4ffc51c834c82d70c4c14c816b15060ffc0e08aee826313c41b0859d0be617dc2be802506424fbc098808308de5072098c4f106c20c849f782bd06e216742fb857d11420e2c214843d07d61314206821b0be214941f4845703d604c2237c46f098913c62be844a87d30c849f784fb127215d427a8a290cae0fa41ff443d914221da05cc4f50a6613c405c930d0879120e2419066821f2c24087854c8907161c76943e789220e2c13880770ec23abc1f3925725261cb468885230906459a2cec57d00c1161e0858f0e8afb00942be85f70be61bc22bec6b5072200b218fc68d23c20c7c0118aca8adb15f41c2456b832224fa28cc87904da1364472450b8efe003403c45038b4250020fac26303e912861b288ca876300941d8447f81f64c62144c06305110ad636c82b487970d843c1434784ce1aca19ec26511c10cbe3a1858686030eec19742a784ce195212bca4b0f01089e4d989b509b22632103c79b0a162c22087c111021e3aa20f7ca8716522ce45a18683136106be149842a818f28344ed408f8e760a62036c27911810186030802d06e60dc44864061811e309c04780610f9e031c03688ab035e0aec06c8323063a058c9ff893103f216fc58b89ab1f5a413c82b892d1a6906be03087cf018e01b4455808f064606bc4a089b90fa61d5c74441af857a1f3c156850280db031c03087cf011e01b415d80d906460c740b193ff126207e41808b17131226ac544892515f901b6047806104960094191831d02d60af42eb806d0a32081c57c406d80c2023c5f180c706460af466a816b04960a9c33881af03de0abc03686dc83df1f3c4d58423094106be1c382bd063a0c141808345150a0d1c36e81ae818f023c030824b0646058c0b480c724f60af43e9856b05662502063c2bd0bae0c741e283011c3205cc1e580b504ae0862050c5690d224782030c44b063a0184191808f02c605ac01280a10ad20c1447a8169057a031c15781c110020a520b4c93101a20cf414a40c782e60074148829681430c740b189091cae0a7c14b828104fa089c05082bc80c3023c8f987d3011e0c8c0b1816b004a395c0b482bd00c20abc156802b12821eac141806d8e620932030c44b00da023c19187d31cae05a415e831d27fe058c14f856b052e028405a834503de11fc22f89470ada031c030877c88ff11fc383929088ff2ad45204169a7fe058c0b5802503e603440f682cb0056001c213406d8fa6395c18e8323011e4ffc0b185d500da0af465680bb060215ac455816880db25740b1816b004a24c40f980d1233e0a5c23f802b00da50722b6cff71b1e44022a1c2450a8515ae400829e848f489c12345439236489c29fc0930c81149e0498513810e00aa237c721141d0d3e05a82bc84bb0974a0e4287801210aa0d7c94102e60a1c1a7408f88de023c0d787d908951446537857488df023c1b8808f06fa11ba103c303060a149a047c02d064606bc103808f0a26112c016831d06020c1401293ff0a7e14440b4453f8a4a29942ba826d216d144e10385130845149e2fd88c30db9144e0d7802d063a023c1808305040e00949ff85130bea17ec4848a010b621082289c52514ca2aba288c5f50bf620544844503935612869ff87e6811f023c10381af0895023e0478207005a4ffc250816993561f9a047c1af005a0c7409d8207004a22ac0b493ff0c6a140c4d5808f0a4a1bf42888b770056021c2154511863a25049f786531061140e10388ab094300b429b83c727fe05a418e813b093a10aa24fc2411cb1095e1a28296840f3994016846e83830abc51a41afa38e06bc0168322835f081c0e0802d035e095c18e8301153e1a945a24257805a1f4c3388025093e25042ca85fd129e175c5bb8256893f0c7424f8301153e) (ReplayFast.packedGroup 6 0x4c44133837906c206a40468299019e0afc214877100d605ac078893d061618243e48142834309548d081a083d70c841b0829903de1dc414c812304ce08241b8837900b203c413d88b9060e0c2c30481eb0a4a0804355857504da419a100c1a900b2228440f8a0283df016412a91a1034207bc33882be83df472c0918299011a068454682a70ace396a0f5c595004d073638f92688397189417841c78dda199484e41c1a12a1bac84b41bd897e16b4328869883434c741fa419d903e2ac20cdc6d10eae1c220c0cbc318820d5c5fd41738b1a3faa0b5c26300d600aa0b4c9991f7e15fc7de41558c3e1b820a4d07b1a6a3efa09fc2230292243a09dc0250fea0d041a84135803618ca095d07d1a6a3f0207cd089129241fa05ec279267d02ee49a82e0816b068c004407f842e14c203ac88d1435013e04388ee803701fc05a801b026a01fc05a804f003648f42fc87050b2617940fa866f0d024cfc1d88535043a085415d820103dd006e00d837700fe02d42fc804f003615140c5802724b61c142c981f50abe4c8c1ff933f05ba011c22f89e700e9006e05a807f0bf2009c027802502561be42fa83690bf2009c37f8593003602f44218315054a15b416c833107bd006e37c85f506d21bfc1c281f50abe006a027c0b50bea01fc2c98025009e25f403f80b5009e04d405d80b5004a01fc3378909244615140eb404f81760dec05a80bb00fe17e4013925b0b260c54337932307fe0054023817323be013a05dc07f016a17d42c9802501f225f407c80b500fe02ec09ac1f5052d02ee05a80f9247a01fc37f86f90bea17e42c9802513560a1c92d80bb001222ac52b866281f301fc05a8673016a01fc2fc802701f204ae2c981f507fe025414c40f9816a17e4013807f0bea164c01280f90177210c2c981f51bd602ea07cc5f9004e164c1c283150b8e02ee9918ae507fd02e613e8296816b02d403f85930fa619c49e4833d054a04ac15e80b901763f7205cc07f0b2602d43e98671067a0a9409582bd009217f418b915f27920e4445e80b9004a0c7c07c89ab051604d40b3869b153e417c8348faf14c6402a09ac07f016a02e49e483910b261f4c338833d054a04ac45e82bd00920c5c18f802501f2179426492ab135e4d2c463825e825702d403f93c90722164c2fe85d30fa619c419e80b9004a0af418d80bf026604ac7ee87f7052e022404a8711084204d42df83111c1e27e40e141358e920d1425080d104b104c652f8a7b05d6265208ac239022904ae05a807f0b2617f42e993c90fa619c419e82bd017e04cc05c812b03c6087410a818108ea10aa095c2bd06360e44012812b1cba150c0438093252e331c388836f062104ae00489ab021f19a451640b9816a009c03f9323122102d605c80b50be601fc2c98025053e0a5c044809b012a0ffc392867908420f9c4e640bb8136104205cc0b50be601fc2c980250e4a19e49fb85550c9202e421580091cd620c205cd3ff063502d603f831901760de405d85f300fe164c01283150cf24fdc1b0837706e2192432587af016a495c05c9323083e4d6c1018b2704e222b421e8959128902e692b842b0112025405c810f040615c447d80d102922002087c501283a124c3b48a950c86146205ac02500fe17cc2c9812b0ec2152494991790422148c05a810e825701fc05d83770b261ebc33c864b27ee17cc292851b177225cc05a40bb80fe0c6403f83150b26009405d83b50012024c04381a5033a04ac47d922700564fdc0a4412b817600240498e6b031601fc1da83150be6164c012849127ee0ffc29287af0172000c28090931a1e3eec8248c831e9102ee03f83150be6164c01280bb0ec2471c7358eaf07160834306860f0c9a19b405a83850256092c50f88f5244e091c09880d9153104ae24887610256137c5b783a2825739ac8e383851d5e182c3078761004a0834095852324ad04c6373828d282e1092095c0250dae086c0e68c0b131605ca05dc07f062a164c01280bb025623d4466820c825702ec97a807f0be6164c248842b07fe4c8c0098015040605cc20b89690255043e21793f70dad02ee03f83150176137c3218521156e140424883a107460aec108821d038e043c9798cd7091e26844d982e304d102ee03f8593071602ec1bd93f7106102ee05d8a9f0856089c991887682574fdc52140bb80fe0c542f98593004a0e441b98763259e0834306864d016a14944f382e321d204d415d8206816b467c588407f8afa01fc2fc806080ff01fc2ce812b064604c40448095063a0d1c09d82970be617dc0b482bd27fe1ebc15780bb016a16c47078cd70daa4aba09dc31d0646025404d89d0825704c403f8095013616742fb8025025604ec3b08eaf25261104106413b80fe04c404d857d139904ae03f8131012a02242ce8025064204ac1ee816a825701fc19082f506e204c414983cb013616742be93ef02561d842a48eaf25260e2c109847d098a04ec83484552016140c7d7413b837a21e426a8bc515c62f9c5498c4c825704c41e5807f06424fbc1b882930b3a17dc09d860f08720b7418583cd025504ee09883cb00fe0c849f7809b0b3a15f409d841f07161304a0e413b8b3a04c403f809506e20f2c19093ef02760a4c04d85f70afa009409f820301a2200418588f111521a4ca0e413f8112009428d8155017e)))) (q (q (q (ReplayFast.packedGroup 6 0x602e80c3017e063c2c88041026e07e4074807f0e5e1c9c10f81a31586000470d83b7071236cc64e8ccb0e1213e428f41a380ba030c05f818f00fe3a142568cab1cf900a603f8ddd034601740144137817e017407480c300fe063c02081371bba36d46e884b3110e1efc44986670dda36e20d1c0bf00ba2c6a09bc07f026e017408d8e15017e03a474987270e5e1c2c1e383c103461cfc375831d004e3a3a0d1c0d703523854393872f0e160f0c1e08a9f063a0de4450413780ba030c05f84a71635017609b805d0452085c093405d834604dc08d807f0e5e0f0c39383c7078226ac6ee805d03f237446dc870b095209ba02ec11b078e0f0409b89ab0e724aac668805c83471c9c4284137826e0ddc10b87270c72068c03b8271044a1cd4a0e935b098d068e03f93b8826f01fc9e28727042e18e409b809b044a1cd4a0e841f098d046e39c863681cf0c646db407f81ce01fc08d40e783ae046c07382b903461ce439383c7078236dc1a3c2871355075e08d80e705720c5c10b83c706a60d1c9e581670762000c0eb43b180ee0f0c1e283c11b6a36e41938aa716290d1e08d83530ebd046e1f3811b063238246a28077196636dc1a38c6c82370ae418c93cb048d039e15c81a90762091c18c87350a76040403b83c30782035c54f811b24b635240738cb8876306a418c810101ae496c08d83b087cf002415cc3190b4601da09bc07704e20a6a08ecdab0571046e08e811b026e2b340f342f78d8e0bdc99643df81e2049a1e6c7611135059601281648793091401288d726da149c8ef4203848a00940ff820323be02bc0df80430a250efe92f8426876301dc6a28cb301cf039c20143a9912e01aa182cfd30c463f3201cc039137d028618280a087434a9445641d78782260c4d5854903ad0e3631f8890869f0d441a6838d07520d3c52f409986a20e341d48098871b0d3452c834f9cca2a1a1a6c34d150e0de41a7434d869e0d342838025071a0e3e2fd85f512f90e361a6888f0a0d0d461a889a7071a2bac1c7897f15cd0e3e4b88351134e06a44ef438d92e20d444d381a907190dbe3a783b906ae19fc436857286a30d342838a8706de48041a88ae70eae49b44b8838d89b628721b7c10106f20b621b3c75724da097c4aa4351a402135c4b8434f869e480204cc01b06ce48041a685070bf2345c3a38ad717b206d40d4802114be08c41b7835106c2294404c84dd0bd502660d48a5f01322fe41c6914f16f90e3629781710cfe0efc075838d0bb90d461a8836f938e2a1a1a8c1a906ce0d342838025070a24dc596835106cf0d34283802506ce20ac2fd85f511f214ec1bc8b2886d325fc00d84aa86cf0d342838729140d0d460d4899a869f136c4b8434d9cda2b3c56b42f188160ffa006c00d00e2054a0cac1950d521702059c2930011016e1e48367058e222a000cfc705e2405c85690af0b420004766803306a100061a68fc706d200e4784803d1e9e01048528001069e00941789017215e16842c290ad1be6188c2de886f0ed645248ad82c7083e429c25b84092152110c059876f00b613f40f9895686d30bc480b90af0b423f1c1a890ac869f025c1a7435190c6412a1a7c10105e2405c8578fc70b0a100c76643478b420ff43dd88710f7245242c88a0b1a06100a1a0c02706390bc67e3904b215e161417890a7215a366c3ea42f186820bc482590ad0222107c7664341868e3f1a178cfc7209642bc1a0834f1d9a0a7ca018da70f7a429c3ee90ad0c520bc41638736869f0d0414690af2096025c14990ad21421ad431486a914250d06146904b215e0d3c7668097068226da1a7cfc7209642bca018da70f7a429c3ee86e7215a0b1c31482f0869b0cf485843479b1e42921a2c12300350d0631490ac867b025c00d4331814a45143c3887d23d603241d6871280331b0c1d680188107507426280250b86020a18fc35d10010aae93d8209111e27320d8c90f251d050e3a981b113d903be07793ff01de006c06b8ad127b23452077c0ef058a165c15540ef858a03bc38781f905c64664012927b09ca050a188c2d7057d03be38781f924f6466401280d901a207dc17184e511de03bc04d81d682870c8432c80d101b2050a0afc15f19fd0c261628209804a082400d403fa0e6422c7a39083007e32ba171c7210c4d0b7600d82c485b3006c44742ab81b20ffa089c23f02250a961c7875485471a642448a2483cf0a5c00441078416041c0f342918b4a1aa469b42678c460fe212fc25f04cd0a3602c813485170ce4138933e850f006c318426d83160022134c4fb1619099e20684192606116212fc40d0e462bda12cc1a925760024091412783520024093424b95b222da123c3c1078a22aa113c5cb0555086e2f490c2807700ec4fb92ec840f0b9c4de861481ff016400d405b80b603fa09fc21d027d068695589af24cd01ae1bc812300d6068402c846c83430dc40358361009206a406b82bf0532068400f8ba1085606a498e82bf07fe157414888d9040e1c3c28e84f30be239bca0e420783520164501895b033905ae0b5842883434c7406b831306c206848d08567040e396c26f92030a4508366648c04840f4c7406a802504aa468493581271cb61c7c9be88ce8403121429141ef84aa1b220f5c1a9139901ae09181eb004201ac14c82bb24fa1dc2035c1eb0642) (ReplayFast.packedGroup 6 0x8e40359261086e2fe429780e50ee61e3c08a80bf05790b7e13b813102e20ef416d823900d61e7c3d087ed0ff20ba417080f5855a03d416f42e182e20ef4035834d17b206d401187a501ba4a1c1708715256d008e035852f0e2e008c5fc42e98e5618645fc852f01ca1e940d981b516262f6216fc22f07190b6e5748515134d0ade00d82be850324c41624277802a0a7c04d8014848f2fa457392d318b508a661f8b0313d503fe00d88d8818719cc1914023a2c2498200ac015004606a43ec843a804708a434d844b0046005403587cf087609541ef4023802a030c0d480230875030e114869b08960054011800900d6468421d40238452471c0618b40802b03fc00a876304ed0056140824700d6183c114869b0e422d043c6801509a22cf497e80030fa20b6c3868774802b01ac30787ab0e4200941b182b7004600544b581ac85b7000c3e8831c856f2344035402380d6183c3d5800901260a044b787210046169a140c059003609de8c1806a848f01640358761048d08a65a2822912fe08a40d48a2d1682136459d4229845201ac3ad82478c1e0a1a114c391087501ae0358229048e176403591c71681091e0358229061a091c13ac39104ed091e03585d9045301ac11483910fb2471c5014229845201ac1c887d9238e0fba114c22905d226c403591c706fa30243024229848e01ac11481a9145a2d041c88e46848f471c0354229a6f201ae000828d184a025c0918229085622c4035829e84030804262414386f2050a0acc75306f2070433985f50bf60562114c2750b5508961bc8cf4843f18cc22f41ab804a0e520a9c4ad095e016a09bcf5f1eba3c7c09b8ead280604dc0d58f611d5a3c7c31187bb10e220b42a886f6826f054c7ab841f1eba06ac7b08f59113a06ac7b086231e3e162c439887d026e45f479c413790de1dac2cf8f1f03563d847a18863026e455422185f11eb506ae0d5801b042f025c991812283573d5c0a9cd8f1e3d050e012868d0692166460c82810cea19b44a14139855a0b7c16d827b0e56130c54d83a482670d7411782c4824f42242cf907e8243162c2c290988237452c21540e785d2038c43040c386e61a9a03bc4cd190501d62678c928073050c4ff80748003046c01c8001018601dc13882250e6a0f1c1e080e705324d6c04b84c707ca370426789c481cf046c0008229042e0f1c1e08127135500e60d480010e721c9c1e383c1068e01dc138809b0531000601c8ddd018634f40738dd50b0a000468281211b6e0c546da812f1b7204e426d8c8d026504e601c8ddd018634f40008d05024236dc18a8db51baa16140978153061e04ce4588ce481cf000415b40399baa34f40008d050b1e00f442c87bf0272224c6e793eb27e236d2000c0390002377201cc12101cd000669e80011baa00e467241219baa0d4c061807704e208941e18217043e0f041c98121052e36e46398a9f0ce606ac1234121826636d41c98d0527e2373c03b85a11bba1a8c31f84a502410e4e000832784b20b72099c353279604cc03b82f506a609c414b824702ce0ec2099c077064e34141a982250e4e085c1e287350d6e06ac354819314a900e603b86a10071030e099841d018504ce0998393012e006c1e387390e4e0f043188c24872701dc13883c7078246a408d829913550e3600d82c0826702fc099430f861e3412099c001026508b637d870104590e263a78a80868b3c1c086908a8223042c0888f1686832de4969432f83b23c0a18ecb07070904de2bf8136813b025c04e430f83b236e2096c12d1e4a00c475d42d58c060b52180c3650cd50aee75e904f20a2416457980570b3e34ba00bc43f07fe005400b8a36857300f444c93d10a161f020bcc5170cb104e63df88930f8200f431f81390719057e0bc815e81ef03dc7404243848614e449181a9093d09be294832e84cb0e4c18041d797ee10520e5c043061d071e13288f283830de444741a18d121ada0a1c231046608d44c9411f812e2bc204cc099004f006c04b81230bf24c8c01340998036271c2fd85f5004a25f42fc801b23aa047c2d581a90412025c21181a1209a026457891f8823f009400d81a9012e17e42fd85f511a61f840a182bb023e112a0d0c01b012e4c72096c033007a3ac2007c12d1cce003a0cac1950e9e1d1462f419598061d04603405b9f0e016c7b784771e5d016e7c3805b1d6a3cbc2c2841f012e3dc47bd801b1f1204dc7b9819503423cfa0d1c56326160ffa0d0c5cb08e506562cf85f11e9a110c2dd8cbf10de1dac8aa41378c4611145d9813710f5063e65488830bdd016e7a6805b02223dea02dcf87031e3b949918f890c4a15fc037828d034226dc0d18f711ef606547aa8f2f0066500c6e2805b0f7a1eec3ee88710396152c163886a83433dec7c3818f1dca01bc9918f890c4a0a3469881951eaa01ac5a1418f9f0e063c7c480bf0341068e6d38f2e834301bc1a2418f8c4a042c05f806f051a048c4f841378b3e2094438883b080a16e4268846481d30434883407f8ec2229a033c27100ee362403180670f1101764dd81c7038100a60fc870e800302fc02e818f0052000402e80c300fe1c9c10b85471492368c69a4029800202fc02e80e9023601fc39381a903420d041ae4001805204dc0fc80bf00ba03a408d807f078e0f04000813d149206a418e8b1f1355)) (q (ReplayFast.packedGroup 6 0xddc14387611399030e05c802300222acc14280c3032e04c2061c01500220ddc06f40b9802a02061bc8011002a01ac05c80de802303d408280e101e2004402c802301860654035810b01fe0eec08a8231036a02045db8bcd17964d9c5e286c3107e14b433e88111012083c9d987f92681020608280230022016406180f101c2042c07f81150462065400a806b017a09e466e85ff023e1fe43fd8809024a30141e98353113e0202092c3bb024a301c5fc8bfd0d8614bc33e8868824b0d6c60b411f802201ac00a827919ba1cc468c82a101fe008c02c80c301e20384082810b022a06d41cb82f506c20d2a08ac195002a01ac5748ad715da2b1c5758ae3047602f41ad8c170a5a19f456f9373101103fe08581050022005403580ff04f234641568bed09aa2f9a07fc0e10022005403580ff1761042e0708011002a01ac08580ff002a01ac08a8bb0821704e4011810502160384078801100b2030c0ca801500d6047c56b823b07a62b1c4048279065a1fe41cc8d18823f04e4011810502160384008811f024904e607080c3002a01ac08a8bcc824b0384011801500d604545db411f802a01ac6ca88090ff24b4c1508d1904f22f2c26e914f178d042e00a806b06a601b4317410581c2004402c8023018606540d4801500d6287453d8a5f149e29fc1dc80bd04f204145388d1914fa14bc30082a1055a296436192d30ff21fec40488691b2a19f41a9806d14e9038601180110352038450e810b018629fc52f805901e2065400a806b01fe296408f89e114f9047e02c81a914f60c9433f89d9023e2024648411f8ff206a403592d30542498493e8a710bfe4b92070c0110046038409280f58022278400a40e1802a004407889e101c103c60088023002a01ac07f834e81c30d5411d801100b2008c061819500d60f4c40487f901c2346415082ad01e2005403584dd229e091a078caeb18c24b4c5f640e186aa00440b880590046030c0ca823b07a620343f7880b110220443d6880904e2073c199833915d6318417a871912da01ac0788015058e0e845f6826f229e3162061c0110352008c00a806b004a03fc1a780c30d1e234c12c82a1023e09c413d80bf117207040708a1d15ae073c57540e183520c944cb805901c229ec52f8a7d14b2042c648867f036a2034408880901ea1fbc3d687f902de05dc19a81e1037629d417a814b14ee12140e440e183520c944cb8059046205c409281cf01c22fb40da80f4824b00540358c0509ba453c60040e19922038207ac80d10121fbc3fc89a30671030e011806b002a004407f834f03521a3c4698259023e09e405f81c1132e2ec45638bb7149e2f2c0da8235182e20443d681e102a22f0a008c023026a0054008837702620de406180f505d6065c4f940f580460054008837702620de40ea40c38046030c035813505b61a041a7801500220ddc0988c0301320b141ae822f01b64aac025813702a22aec3128260818704e409a8023032a049416d8011002a01ac1bb83790262030c4e789f313b620fc1d781cf101209c499f829901ea0532061c023026a00540088377026200e41bc813905b6030c0a781d598ba065e26d8228829f008c00a801106ee04c40b883bd06f20654092835300d60bac602867f003623645ec81b50d86296c5fc9261267e0a841388340829b273c4eb89f313e227a433f8b2a827304d40088361002904561b0806c8173000401286870c221d6c30786b107ee02e4478410b846608d452f81a913b5041600a806b06da09e4346889f25920204008402380d615e4035801506e2008a07fc0f1004a04e2070cbc9039e3172040c0f1004a4ccc13c85cf055e337404088c881bf2acc008c011002a01ac011ca3d1d2e44dc14f822f05b90046035801105620ada008c00100d6005413b801100460aac0928025052e386413d827d132e0adc15682af05ae29ac191831b219e4fbc32780d3058a15ec0fb8597045227bc46e86ef0435008e14b802504f609f415b82af056229ac4908322802301ac07f801500d637fc16d801113ae06d44f889db0e9e09dc098834d0072273c1aa83d310221eb406f801504ee168c4a2401184ee04c40118c0301c2030c1aa801081c300546ff806a804700540358e1905b60bac5ec81b504ee04c41a680c30022008c31787ad01bd030e5db82eb1791008e16d81b5077609dc098834d0ffe0044317806b06aa300c01180c3032a049436192d307360a84194926110ce18045fc40c3802a00941c781c080230b6c13b8131047201ac0088c03179205c407088111b2a317c340834d17d637d460b87a718ba052c06140e184ee04c460182db002a01ac3d6801b11b20d345f581b501be31742d181ce81bf006c13b8131002a0704092839f0451004616d8277026208e400a806b05d62edc008806f02160a54138801b1fba2364602834d17b24dd40da87f10322270a008c277026205c41de82eb129a0b6c11c81051d7232d406f87f10f4600440cb81d51d9d037e00a829504e209dc09882eb26ea3f74602401184721e8c107819701be03840a7814d0021041613b813102e20ef44a682db047201ac16f81970296053c0a680f5069a2f640da811505420abc1178105057a1ff43ff87ef0516083a15ec1b5072e0bd418d4105820a037c07080111dd50a2e035852f0e360a2c5fc4115836a) (ReplayFast.packedGroup 6 0x3d0203ec8f703c501ce0398ae300fa1334570407380fa01cc57380c90196137450e40c98192287407f824f06e64692064c07d104201ce07d80c900e604d2064c01115ae01cc065888d00fa1d2c50e835b07ae203c4428811106a269c12f8adf01ca12ec47f890315d2047c07e86011efa111c5108557037617242da85b708024f540538a8b104e2094563882f0ab61b1405d40738352287403e88210352287402c8ae900fa1a6c93493110eca2bb40398ad680fb03240828aeb02222ba40648539022e2b5c03e8ae309962b8208bc38115d504465568aeb12021f9457580c90706041650e84d915c103f64d38ae90e9e004456f811f118903265758ae701920de455640c995d6057450e875d19e62b8c2678ae080e72bac1ad87410dbe044407e823b0022277440888350f26187448084bb04be2b7c08289a7023e155c07284eb022e2314053807327aa1e14064411186b61b7c48084d515c6097c56f8a21134e041604b926904aa11ec309812323961c8410088b881f703ec3e740fd89aa2b8a07dc3711559032e07f8ad701962bac14680fa81972b5c0d489a7002205fc07e8ae7020a0d4c1ab8aad158e230434b80cb266a28c41388ab915be0d440718406820b1d2c0d489a7047e00441eb8811106a10a4200840d051a2b7c2ab8ae881fb03f44b080ff81362ab207ec377155903ee574815d00fb05fc0d489a700fa100457380fb10722b7a07dc463047e1d3c00880e50c02155c3228449106e204c2b98d9106a61bbc1648aec81eb160415c40f18d4200f444c92f10f7e154c449866081df0fc43268e0481bf0a0c25040d382220d12066cd8f1f7d02ee0dc836e815b06e40aa409183720992041c1b922c901ae0dc93b280cb06e4107406383721dca01fc1b90e3900ae0dc87b6805300a44d68fb08053010401e8f4480070044001925d041200a4155802b057e1ec466a8a110d9e254c078867706320c543cb841308d204ec0a6402b80520aac0018319000619cc10482bf061203444768029055603bc0018ab324ba49ec015803f0cde19dc18a913b00c60e141a181c70e6e2542031c0b30dbe0d84031806501fa04ea032c26b024a0474041845a807f0824423402b8412211c36f927b156603bc10480290612018c99f82bf01a20364012803f118e0a6423f880111f625cc22987b3060e15da014c209058a082415f8ab3004a09140b3922701b21e54104802901de000c93d86df00ca159c2b785df0bb60ac42f0897911da01ac38081f101ea02e4041802b01fe0a8c34b8029012206f42294091848a059c9138003004a057c18a8640810703ec031406b91da03bc1228167000607fc0df89630122124c59d406595660094001866f0cee15ec0328209038a3354423816701de49ec36f88c7007d0196001809106ee08b414b406388be00fa014c6730007000c01488a30555018691f80ba8053019493d8ab3000600a4031806b00c20b8c190817906ee020a035c06315660184387406584120a92014c20900520b12031c379000500b606f80088007000c016806b055500b601682a50bf200b6559925d005a0b14001c0d91566000c00d82a4800702b4190810502f207dc0f8806500c62acc92e927b0dbe0744016916b05c603bc06882bf02e621fc09e80cd0fd61b4406992eb0512000a066d25d00c601940568321020a2acc016927b05c605e441883848007231c01282c7056215ec2cd85b3019a28ac0018f351232293409684ee827b15a42b78bc10616236c72d8197070904160328ab324ba1c3c2fc802c819b3edc7a381fd2119019603280ad841200a2032c1ab0555018e01280cd027a019419180ad03f229ac49280630499019609e80cd015a085410e8ab3004a01940fc8163062623dc492890f020901961b28363027a03340568215043a009493d8321028207fc19f83030a2e00ac0328950827b03341118215043a497493d8043009205f41908ad303fe0c8c0bc830114850336012820901a2036438787f501e9020609e804903522e8401281ed03e6033446781870101075652481a9135d06e600881b8839f092437a89cc83930a3c09b41c184561222027c72b09da453200ec013003a013a0b2c24502ce059491392890406024c1e481ab06a607041228167244e059404980250f2a03d405f809b01ba01bc949873d0022051459441c18352059c0b2809b136106ee11f8d42832f009429582af032d016e02d84992121065e3ca808082f7059c0b2c4f702f6477c122816503f505be0b381de829f25ec4ea8257146105360e383848237046c59d413b8cee19bc304411b971a453c4f081ea811b023408d83a882730b9c16a91ad071104c61678b8900b50426a0180330211049614c8737053d047e4d38adf08c22ba2000c0010ecd034e00080d2822b0004178410b800212f2082c001027503fe000825281eb00043c440f18002249a070c0010859037e00083f28187000416540b980020882040c0010431001e00081ed14d607cc003407f8a1a08dc58091a718f501ae0b38806804701646074015847a08c4573401180d6008c00a801101023012008c0110172037c02c801b00d6008c05c827714be004406f869b002a01fc98240b9804601ac00a83772626297a035c06b01861d8407080b904ee2732035c06b1136030a070c01500d6030c30780590172))) (q (q (ReplayFast.packedGroup 6 0x20248d583af019e2654034805f06a60a3453d874100d6020432e80530de629dc361809880d700440138a7f003601cc52f8bff1016220440888350f260ebc0679159132a01a402f828d14f61d0447388eb00d629c4425812d0c021a0c8c4855713fa03042f3917f0b3e47f43bc86a30d7a1bca035c01b00e6009c53f8a5f075e033c4ca806900be0d4c1468a7b11d201ac35a80051abe1974344869f00a624842198a7680d7097c53a8011004e29fc00d807314be2ffc40491ab019e265402f8353051a29ec3a08a7d132e19f405e8a3f0c0622bc03580a8819f025c06781ef14e1033e02f83531dba006c039897f004e025c02f835314fe004452f842317fe453c4048a3f052a02fe8d5884880d3009c53f801b00e6143c539405f94e600440138a7f003601cc0348a5f17fe20443d683af0a1e017c53b8117023e12940f240998132296202fc02714fe006c039850f002201a452f8bff101246ac1d7805f12fe26541468a7b0e82026452c86c303a612c41e84099851a29ec6d88a67021d01a6956805fa38e006c039802714e629fc53e865f0a1e004452f8bff075e20241e8811f23561b0c52c89551b62299c12f82a1147e0b4c538401b945a006c51e8a5e8037006c55989948037009c1468101003629fc53d8011058a0afc05f82a100be0eac52c88d9147e038c8ec8c750fae0d4c3c9829f00de044a02fc28d0036067453d4027945a02ec03489950212009c155828d14f6273404c8115069e033c46c8a3f0222017a08ac9cd013229cc01382ab00e6117453b8505036e0a3453d810914be1d3c0088c530765043e15091d9147d033e6f09339177e1a5412b406991d2056408488e9262201a44cb8259019e03544c3941c80d3040401380110132025c82d8ebd00f61de43dd80691f59009e0879311004e0de453e81150212297c1468a7b06a60044087927b00e60e244088793132a117453b8a730a0a049c05f8c71129628fc3408a58824f009c162411581760a34087931102230d9c425410f94f202ec53e84d714e50426146801123aa471c50c800c81770da4001867301321d4c12d40a984e20d2452c405f8c06038c52f823f077229f43a588e711d600444cb8a4f0ae631d476081bb0176204440480a50b9a00bc8d588af04e601e43b6877702ea02a40324051a5165072023c0470022004c08493bf100a026c5a24047821e042420f8047004a03fc3198011001a004c0f3805f064e01449df880518ba27cc2308c350396331c0d18d1d2525014602f8025001a117c0e58051198d043e04b810980260044084925b100a042e14f8b44821306b4008829f021d004e0848b0d000a1d7467a815707c21ad48f38d5f07da2d9c3d78523004a23e408a8211229613e400984330f99042602680ff0d6a357c1f687af24b64e94893841f035a048c6af845f01f33b5c12440e58f3a327a055c4af0191029e02483268103108c3e28ba480fb07747b684b1221d01de0088ebc80a708fc1758745086a1f1a028c8b101ae000c00d86b5100a0c8c0fc893100ba0a5c5b2404d80220032020c0fb058900f608582c2802f06b4012853e801b0104846804d062a251c006841f20fe005c7a38fb7007a422482986a91bb500368448ec3002e3d1c0c88fb70b0a010484689470b2e449c8318f03022237140ec800c809b3edc0269089008242344a38597002e3d1c6e49047025e01dc807826301023b0c03e8191280625dc24c81090f721f04842907f22ae04a43bf91270c9a16c437387d1121601ec781857b058e0c94005805300a208cc0ec85c505520be417e86c701c90206020908d277e251a03ecfb72112005c7a38aff1d8501de82380171e8e422401e88590f821dfc03b856b1d8501de00b8f47211213fc01e88590f721dac0268947083e002483f818b00ee4632026d089128e005c7a3804d201e3edc14c803d083e41fc03e904710b213fc3dc876b231a135403b407d808242346f6804da112010484689470b2e005c7a38fb7007a16140268ec30322418c42c87c10efe242c03d800d224e0cba026c0171e8e00f48448947083e0a4c09390530d524bc2020c017008219741914041809a0104761404d802e013432e8293015501367db858f002e3d1c01e865d009a411c0208ec307960024844818b034a1a8405586bf205612348424041802e3d1c7db8041211101367db80171e8e04bc02687990f7e2262026c0171e8e3edc25888b308e209b47614041832212c407a401780824ffc844804d211a1a8484580171f6e418c375854f00d1013692d80418dca005e7db801720e633a42538495210e42140aa801719d241cc24a90852262193425390871f6e010484485930e0a0c5c9f083190d3633d401289bf01f2403c26985b100fa149200bc04d002e421c254914b2119005e0af90851f6e4ffc00b925f0ac2485490284e3014e07e404080fa814f420c8458f032486029c0ed415f892e496c846415593a6420c84585c92776138c49d8817104610c404f80a703aa3c0a0a6c24313ca2b6a0a0c301030a0bb409ec8b91a5504d60088646825b297c53d8995185a29c208fc01114be29fc3608a76822f297c53f84e714ed044601e83e300f1041662f846318b503fe00d8097042e10aa07ec09b23b503ee02580db81b6006c17d40e5836a01943ff839c81970ebc58540c98022) (ReplayFast.packedGroup 6 0x8945948063180a004c26d91390031018e60080c70099003e0a8818d001e018a017c5cb014a00bc03c876d0eee1dec8ab87b506620bdc11340c7851a031a04ecb25013900de2cb93f6801f00dc0074023820a008a045c08b01ed04a607f8128821312e41e740978212090c04b8132827712349028320826f22dc1ad8c648237188c006403f8d8600fa030c6af1846347c345806081630b5c3044097847e025a020c00301fe0afc058811b116210aa012c0250a4d006e00d8040826b006c894403d804a00f2054c01b015104ce00d814c81f7006c07d412f80360dd2096c025152102b601280ac8253006c10f41278036212a01cc01b0071019e00d8066824b00940d84123804a04fa063c01b018d047e00d898e8237006c11741178036235208ac01b145d044e00d845e8223006c463410f8036121a086c0251241042600d89e4820f006c41e4101804a241207bc01b0edd03ce01288fa81df009447c408580360212075c01b07c903a6012848a81cf006c69c40e58036331a06fc01b1361036e00d89c081af006c4f940d58036272a060c01b1339027600d8a14812f006c4d4408d8036272202cc01b13b5008e4fa801b812e048c06b8023012e023402c809d009a06a460789150036056a04ed1c7013a01645a18097229e049421440a18322006204ec0970246035407f809d069e067204ec097024609548e5931d0c260a9c0e683a280474e2401180470269008e04b80c113c2008c06d82ff0142050404e8387089a1b9c8cb898501aa037a06dc9e103522e9204ec0e51af6327a011c9e1013a008c02640a18142264410983de8183025c04e80db249606a406089fa81b706a421140c183520064026805905a2006c125409d938e027412a83df0dce030204ec97f0026461c5a281a9013901d64c08aa300ea321a032c3bb00c900ce1468b42801700cc086800b01d1036642d891c81a30eac09b40c58a1e07a2060c097085102fe2bf802f031d02de31187da815f02bc05b82c0813b136c00c4091827607d41884065836a0192040c1530fd101b67df909d00a742640788f4a806b3b240c88f4a805703fc18f401f808a007c04e400b80160312009c03517f6004c1a98011004208fc59d837918822e0440687ef101220443a5836117860ddc00c83b900562732010c01316760de44f581a90032310426a8c3900a6004401a8bfb00260d4c0d4801900b230fc2d788092356046c07f8021057e0b3415082d31855014e008803517f6004c1a981a90032016461f85af1016220459d80970752197408d82c701fe310c55980730db630ec0298ac904b20afc18a84df1cb5014e59d8379002500d659d837100272cec00987cf006a4de406c40358026039c59d40139676014c5c68035002630fc1c58cbb25920602009c013003200d40488c3d035227ac02bc011010d00d6008905900222fec0098019035227ac11f8b3b01fe01b461f89dd102220d440687ef00a62e3482d809b1d7a15fc14e804704e209e48278bc3006a4b5402b8c390576155c2068c2a80a700440098019035227ac59d80ff00a601b461f860317f608fc4ee8809235622bc138869c80db004430e804720b2416c827835f0101014e009801917f6014c03688111012203c3c991ab110a0a345fd8091187a1d440d489eb01c6004461f837501c2180c04c82d510aa4d343168073018215fc0c7409196760dac1288157030101b60d489eb047e004493c9281187a39ac61f40539676004c00c809b03522fec4b280ad00e60d3c1d78c4305b2014c0c0401397f603fc59d8011047601b461e87510122004c8d5880907aa398c1eb8c4106aa2f0c44780da8123046c036818b0022073c068401397f601b40c58b3b0022024413890f5185609244e686b50d1610346af8013107203bc213818301ee2002048cbfb01222f0c0c5806d11820922048c06d187a00441aa919300da30f40c58b3b0492073c4e6868b187e14ec621853d230e27aa036c23b077200441468c3f0e9e01b45e1835507ae203440888090fde00ac0098646805746ac41a8171051a30fc0c58c4112aa135433f833726ea097c615860100561aec048811b0f96155c4f5409185ea004407582d318ee0a8404881b3074e2f92036c23b03162cec0088749188225541ad8b8104be01b44608809185602fc5c640e7840a4e9c0e740e186a6005a06dc14314b903661ba804c81a30dd400640cf812e04ca061c0d901a21282043c463001900f619e8087033e06644b580e1007902a605482c4817b0db43a440ad82ce246a054c0070092036a003c163004a07b40f980a9000e030c21440a982ce132200ec0250039028e1c186b480a7014c518409988c6039a007c0a3001d022e02581a28103160c6b4407f8b06099a035c621015901a6119810680bf0c147ea40538d2a053a00bc24502ce489c00b40518c060b92013cbff075e4c1c1cf4019803228b200dc09701e64a2c0c181870279006600c8a5f00a629e40138a7f051a29ec00d8073242e26540089369075e49d404b8c6301e63f748e58050803300649bc8a2c8033014c53c802714fe0a3453d88e711d6265400c92d9147e1e448e8850914e50066029828d143229e40138a7f14b2017c039808b003201fc150856480bf47cc1b88a2c80a7017c1a987cf0022009c53f801b00e6297c5ff880b1102)) (q (ReplayFast.packedGroup 6 0xfc01c801d168d00c600e8031168e00fc01cc3af00e500c600e8b4700e603fc008803301be001401f801904764a0440491ab23b20a8440887ad00264e44062402f803202945a24021806602045a0401d80620c9a00ac7910009000600a800500220084070824502ce03fc01f803302f600740378093007603cc00080dd01be1d3c63a929f0289008600880ff002a002c5a2803f000a008406f8083047e00cc01c80731226245c1d7802e8073033412f804f002500860108011002a2d140028b4101be025c019803f0e9e118c03580590a224742017c0e30e9e081c6c886a90afe16d463a81391d82015401740218042008e05c804c802b1f6400c4005960a015c6ce800500722c12002c015000a2e540458b90802b00545c68b05099a008c1bb8251013646945c7402380322e3400284db172900565ca8005971a001400a84d90031005605d8005002a2c141c180a30fee03f48f3831707450016002815d1721001600c80db160a008c1bc8043000a19ec029835502e215cc01d880d0fde4adc14d4053960a0de467a80bd171a133c5b54043960a0de45c680ff0086054403c8abd06aa2db4346827f01860b12021cb8d0086133c5ce4043960a02ec5d384b506f2010c1aa8b6d028645cc5b9831701a1010e25a837907da00ec064829b062e134c1df4015972e036c0118b73002a2e342848b7d0756319a00ac01500320e0400a804300a6022c06c4053960a005400c92c71721010e01080d7148a2dc405f4015802a010c06580e5174d010e0c580bf18122c1200ac09901ca00540398b7301ca010c5c8807f08c6036a021cb0500da010c029805d00ea0dfc8f9805b01aa4b7a072cd9d1609036603a8bac81af1d6458240bf817e2e5206ac4630045032e4f18b0480eb036c5ca80bf00ea2c141bb816f160901d603a8ac10117135c5c64075804601d45829217007101d63ec82410dbe032c03a808b08c601fc5b940cb960a0dc474b871f26ee08441d1830700560a7a045c4dd011502fe26e801880eb01d406a8ac116f62eb4120846300fd02668e385ed1f020fba02bc02301b6015c5c8408781960132041c021168d020606f803f05d6021a03fcb0110ba22043d4885b0ff2143436183ad0736206c8f282f502961974190407da5b22c8203bc2b30fbd01ae3a6860301c602640dd87930d52222437140598c06216c42f88652356450c4428813115e215430a862b017e0f5a020c03b00ed008607f802100820c9a010c46b0026004493d8073017613ec4b3819b0fe600640a891c7007e0d3c26d802101ae2fcc02c406986ba020a032c03b01fe004430d800b02d2011c0c480651a6a41f483c80f11e8901960148f1d1a763ef47e08fb1032622fc54e8895021215642a9863d103a1ba403f83fb109e01ac06c84e080c70204312807c8077018c01d8d3500c900ee031849500d203fc01e8009011200ec6c78fd4807700ec022809f81ca058c096403b80c616246c7804500c63f3c77581011742027c01d4035806a0132041c0831d2d00d617790790c5200d2072c0e502d9032e075810e805f20243fc88110f262154638802f151d020e39080e8802f2d9c5a3815d0172005c06580831555032e00880ef019600fa077c15d1662020e0ae8017002202e40418b4081d70a3409b40d3851a047a066c28d022902e61468110813b0a3423c4085851a0212047c28d01d50236146820c81170a34523407b851a2a8203ac28d175101b6146808c80bb0a345d1405b851a2afa029c28d1255010e146892880470a345c94021851a3172003c8b100070a3407f800b001a001c08980fb07c2059400181270042008c021912f0dd6426a011c28d014a3172010c28d013a114426d8020800f008c0298023008e03fc005800700ba0a34190800d009645b4097805b065604ec0a3812480b70724375805a80bb03ec0f880ff000e012c04591c707c2097c227929302ca11fc8ae81c10e4633448a684530fbe048c20f808f0171008e146800d01f6000c01183e104be059403a405381fe0172021c0ff006b188c00540318062012c021842a806303fc00181348017002c76480cd20f600c420f9080806342642cf8031213a1a84a008fbe80630334018907a801700d47838fbf02424264a0187c10f16002c0064031a4b600c201ac00700633d2c077803500da3efc84c8f4b1d9200c442c87c10efe014c84e807b1162034a029c0531f7d00d601a806d9e9601b4077d07b095e0522036c41f00da165c3d740b9944a0e12055c0470855001e0038049809204d2041c0cb00e501e60a580698156018a032c0111f59018e0238011209d018614f80328077074401d40598e9e1f0a027c4cd167900fe59480398072301403c8bfd099a004a01cc0630eba00e41bc81a0807302ec031803916fa0a34601860300f22ff405e8bb70d0a301c0ca84b500c6055c10883e100e61d742a084fb0cba020c5ec82b5021900e603183cd180601e45fe80bd176e1a140bb83bd0eba016407b8401038646e415782b1055a2f6401c87f1009e2fe403086010aae19cc4198c07032a00fa027c063017a2edc3ae807917fa150430c933f009e09c405c92d501de0d4c1f6403997b2018c3ae805900221eb42a0926d09f600341f0807300720d3c034806481ef10841bc8046818f133c00940a589b6004a03ccb2900c6) (q (ReplayFast.packedGroup 5 0x341a9800704e2003c14f806f01fe002c05382811742274400c802f002a0c948b98ac5022e0f643f188710a961ab4028401581fe0054005401b800200440068353001e03fc14f806f0042010c02081930d52006a010c353000e09c4005803900621aa40c98a6d00f60304301862305c9004600080ff00220084000801101fe002c01c800f0096005608d809c8023004400a800106a603fc732804d02c200e4354810b005a02bc0124015800203fc00680150043003c025803f013900560008353001a001c018800f053e012c03281810092015c25780370069003600880011cca00e43548b44800f0a5c00740018022008c00a80ff001600e40008031004e02cc0108327000e00d401480b70019009e00080a1004d000607f800106ee03fc008800b007200343118032800300ec0008060800b02c400240018002017a02bc09100090156000829080a70b1c08e404f858e034a026c5370009012e6ff80048093000451d4047858e0212021c2c7011d0106163808c807f00046a9403980023ef201ac0011f6100c60008f1c805f00047d5402780023ada011c0011f5900860008f8a80370004795401980023ee2009c37906f6003a001c37106e6003a000c001085603fc0548327000622c419040038026006c00c83270022000a00dc317062a0082009c01900020a7c18a832701fe0c4c14c833b06ba006c0258013060e05aa009d3ef0262004a00dc2bf06ba012c00d806703ee008c0d3811c80470c1c03b4019804e003c019801901fe0c4c1b983150046018c083402780020a640d7829e804706240008d350da604ac7a2907901ea062c00740198046006400080ad001d008e01180ff00920c9a011c019004300040d6800e80330a7c000c001002b03fc0544001802a00641bb83b503160f2c0008481019a013200cc019003b0c9c00880068033003c00a80ff0022363c01a8d8f052600a407684a32019005602380150f9e01bc020801904a2077c4298017173d00660378041002200646c781931e89005600a809b00450056032800f012a452c07f801523e6033a00ac421002a01bc020941d081a021a00acd5f009a03e4094400f805e00540078f8100e5005600e801500422d7c13a800e802b006401080e7001e00cc05c8b4101be244c48b8b0100fe01f400a8b208043471c007c00f00420f84017400f803a2d1c00c8031001e03349ae840d018e2cf2007c03f003208ec00880df007201cc48b891300664a0440887ad101200c41dc8043233a009c0388103001e079440d8b3f14ce2c82013c03f003208ec00880df00664a0440887930232082c0138012808700bc13480208073) (ReplayFast.packedGroup 3 0x2001400191f2800b00240028007000230241c0801e8013001c0028045000200f400487cf001e3a5c39081d7283900261b880b4800f000c00080ff0f9e001403293950636193c1c882bf07b6267c004872100d20f7412e40058156000e00180018016000407f801d000a029c0098007248a027c16240058016003400380ff057e0074000835d06460c6c179800f0cda3f74015808907ba00141818052801b004c000400b8002002c006803d053e005a006c0010fee005c005c37b000300041a9801100360034005804300820d6402a8047062e45cc027400b800200e400d86a90022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30853 : (runProg 6 (evenMask 217) (s30853,get4 s30853 0) p30853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h82 h86 h88 h90 h94 h100 h102 h104 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z7287 u82 82) u116 116),(R u1 Z3 1)⟩,⟨(R Z721 u94 94),(R Z4887 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1765,(R (R Z5721 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z6464,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z173,Z3823,(R Z7537 u88 88),Z173⟩,⟨Z952,Z5030,Z952,Z952⟩,⟨Z2109,(R Z5847 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3031 63),(R Z6664 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,(R (R Z4154 u38 38) u102 102),(R Z7753 u104 104),Z353⟩,⟨(R u90 Z1262 90),(R Z5210 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2352,Z6110,Z2352,Z2352⟩,⟨Z3215,(R Z6949 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4686,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1439,(R Z5457 u106 106),Z1439,Z1439⟩,⟨(R u49 Z2543 49),Z6246,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7162,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7359 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4916,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5748,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2870,Z6538,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z195 1),Z3873,Z7577,(R u1 Z195 1)⟩,⟨Z1023,Z5054,Z1023,Z1023⟩,⟨Z2144,Z5956,Z2144,Z2144⟩,⟨(R u44 Z3085 44),(R Z6708 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4334 u38 38) u102 102),(R Z7841 u116 116),(R Z401 u104 104)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R (R Z5249 u20 20) u38 38) u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2398 u102 102),Z6155,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z603,(R Z4751 u20 20),Z603,Z603⟩,⟨(R Z1495 u94 94),Z5497,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6283 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z7194 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7483 u116 116),(R u1 Z45 1)⟩,⟨(R u15 Z767 15),Z4958,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6566,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z4008,Z7646,Z258⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5100,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6796 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4486 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R (R (R Z5281 u20 20) u38 38) u102 102),Z1375,Z1375⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6182 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R Z7083 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4804 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5607,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6364 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3495,(R (R Z7214 u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R (R Z7514 u88 88) u94 94),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5004,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,(R (R Z5816 u38 38) u102 102),Z2040,Z2040⟩,⟨(R Z2987 u26 26),(R Z6604 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),Z4078,(R Z7696 u94 94),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6038,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3182,(R Z6894 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z488 90),Z4550,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1422 90),(R Z5310 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2527 113),(R Z6220 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z7126 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z692,Z4853,Z692,Z692⟩,⟨(R Z1657 u88 88),Z5661,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6400 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R (R Z7250 u82 82) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7308 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z730 15),Z4892,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),Z5726,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6482 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z177 100),Z3831,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u100 Z177 100)⟩,⟨Z964,(R Z5039 u106 106),Z964,Z964⟩,⟨(R Z2130 u106 106),Z5855,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6690 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z359,Z4174,(R Z7763 u116 116),Z359⟩,⟨(R u90 Z1268 90),(R Z5216 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2360,Z6118,Z2360,Z2360⟩,⟨(R Z3225 u94 94),Z6970,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4730,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z5463,Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6254,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,Z7172,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7381 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R Z4924 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5752,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2878,Z6546,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z211 1),Z3880,Z7611,(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),(R Z5061 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2148 44),Z5966,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3091 44),Z6727,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4357,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1345,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7049 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4764,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1503,Z5506,Z1503,Z1503⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7200 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7497 u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z787 79),Z4964,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2002,(R (R Z5804 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6576 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4036,Z7651,(R (R Z272 u22 22) u38 38)⟩,⟨Z1130,(R Z5120 u106 106),Z1130,Z1130⟩,⟨Z2241,(R Z6019 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z6804 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4510,Z455,Z455⟩,⟨Z1388,(R Z5289 u20 20),Z1388,Z1388⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6190 u82 82) u94 94),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R Z7091 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4810,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R (R Z5622 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R (R Z6373 u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,(R (R Z7227 u82 82) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u65 Z129 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5008,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5825,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2991 u26 26),(R Z6619 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4086 u38 38) u102 102),(R (R Z7714 u94 94) u104 104),(R u15 Z317 15)⟩,⟨Z1192,(R (R Z5162 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2319,Z6062,Z2319,Z2319⟩,⟨Z3194,(R (R Z6903 u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4606 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1427,Z5432,Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R Z6226 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨Z696,(R (R Z4868 u38 38) u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5676 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),Z6416,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3560,(R Z7255 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7314 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4900,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1798 100),(R Z5735 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),(R Z6494 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z181,Z3845,(R Z7556 u88 88),Z181⟩,⟨Z969,Z5044,Z969,Z969⟩,⟨Z2135,Z5860,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6695,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z372,(R Z4212 u20 20),(R Z7799 u104 104),Z372⟩,⟨Z1287,(R Z5221 u20 20),Z1287,Z1287⟩,⟨(R Z2369 u38 38),Z6130,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3229 u94 94),(R Z6998 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u44 Z580 44),Z4739,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1456,(R (R Z5477 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u49 Z2551 49),Z6264,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R (R Z7181 u82 82) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R Z7404 u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),(R Z4931 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R (R Z5792 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6555,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,Z7632,(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R Z5070 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2152 44),Z5980,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3119 u116 116),(R Z6741 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4434 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R Z5264 u20 20),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6166,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7054 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5589 u38 38) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),(R Z6338 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R (R Z7205 u82 82) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,(R Z7503 u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z791 79),(R Z4984 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2022,(R (R Z5808 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z6590 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4050,(R Z7671 u104 104),(R u86 Z281 86)⟩,⟨Z1142,(R Z5131 u106 106),Z1142,Z1142⟩,⟨(R u44 Z2248 44),Z6027,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3154 127),(R (R Z6832 u94 94) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z472,(R Z4527 u106 106),Z472,Z472⟩,⟨Z1393,(R (R Z5296 u20 20) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7108,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,Z4834,Z671,Z671⟩,⟨Z1628,(R Z5636 u106 106),Z1628,Z1628⟩,⟨(R u113 Z2727 113),(R Z6386 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R Z7234 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3794,(R Z7523 u88 88),Z146⟩,⟨Z917,(R (R Z5021 u38 38) u102 102),Z917,Z917⟩,⟨Z2084,(R Z5838 u106 106),Z2084,Z2084⟩,⟨Z3002,Z6628,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z334 79),Z4106,(R (R Z7727 u94 94) u116 116),(R u79 Z334 79)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5172 u106 106),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2342,(R Z6090 u116 116),Z2342,Z2342⟩,⟨Z3199,(R (R Z6910 u82 82) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),Z4638,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1431 90),Z5443,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2535 113),(R Z6231 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩,⟨⟨Z706,(R (R Z4873 u38 38) u102 102),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6442,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3578,(R (R Z7274 u82 82) u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7332 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z4909,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z5740,Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R (R Z6524 u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3854,(R (R Z7564 u88 88) u116 116),(R u100 Z186 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5050,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u44 Z2140 44),Z5891,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3068,(R Z6703 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z378,(R Z4230 u20 20),(R Z7828 u104 104),Z378⟩,⟨(R u90 Z1330 90),(R (R Z5240 u20 20) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2390,(R Z6144 u104 104),Z2390,Z2390⟩,⟨(R u63 Z3241 63),(R Z7031 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z593,Z4747,Z593,Z593⟩,⟨Z1469,Z5484,Z1469,Z1469⟩,⟨(R (R Z2593 u82 82) u116 116),Z6272,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3417,(R Z7186 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7424,(R u1 Z41 1)⟩,⟨(R u15 Z763 15),Z4953,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6559 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3978,(R (R Z7640 u94 94) u116 116),(R u65 Z238 65)⟩,⟨Z1075,(R (R Z5093 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2156,(R Z5986 u94 94),Z2156,Z2156⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6752 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4462,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1366,Z1366⟩,⟨Z2454,(R Z6174 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z7071 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4782 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z6358 u88 88) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,(R (R Z7209 u82 82) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R Z7509 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z810,(R (R Z4993 u38 38) u102 102),Z810,Z810⟩,⟨(R Z2028 u104 104),(R (R Z5812 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6596,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4064,(R Z7685 u116 116),(R u86 Z290 86)⟩,⟨Z1168,(R Z5141 u106 106),Z1168,Z1168⟩,⟨(R u44 Z2255 44),Z6032,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3165 127),Z6847,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4540,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1404,(R Z5301 u20 20),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7119 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,Z4845,Z688,Z688⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5654 u38 38) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),(R Z6395 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3545,(R (R Z7244 u82 82) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3810,(R (R Z7528 u88 88) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨Z948,(R (R Z5025 u38 38) u102 102),Z948,Z948⟩,⟨Z2096,(R Z5842 u106 106),Z2096,Z2096⟩,⟨(R Z3012 u106 106),(R Z6652 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R Z7745 u116 116),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),Z5181,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2347,(R Z6102 u82 82),Z2347,Z2347⟩,⟨Z3208,(R Z6915 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),(R Z4662 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1435 90),Z5451,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2539 113),(R Z6238 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,(R Z7156 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z715,Z4879,Z715,Z715⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5717 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u86 Z2794 86),Z6454,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3589,(R Z7279 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,(R (R Z7290 u82 82) u116 116),(R u1 Z4 1)⟩,⟨(R Z722 u94 94),(R Z4888 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1783,(R (R Z5722 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R Z6468 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z174 100),Z3826,(R (R Z7539 u88 88) u104 104),(R u100 Z174 100)⟩,⟨Z960,(R Z5036 u106 106),Z960,Z960⟩,⟨Z2121,(R Z5848 u106 106),Z2121,Z2121⟩,⟨(R u63 Z3036 63),Z6667,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z354,(R (R Z4155 u38 38) u102 102),Z7755,Z354⟩,⟨(R u90 Z1264 90),(R Z5211 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,Z6112,Z2354,Z2354⟩,⟨Z3217,(R (R Z6952 u88 88) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),Z4710,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1440,Z5458,Z1440,Z1440⟩,⟨(R u49 Z2544 49),Z6248,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R Z7167 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7360,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4917,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5749,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2871,Z6540,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R Z7594 u116 116),(R u1 Z199 1)⟩,⟨Z1037,Z5056,Z1037,Z1037⟩,⟨Z2145,Z5960,Z2145,Z2145⟩,⟨Z3086,Z6710,Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4336 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5251 u20 20) u106 106),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6156,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R Z7045 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z605,Z4756,Z605,Z605⟩,⟨(R Z1496 u94 94),Z5503,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2606 49),Z6286,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3437,(R (R Z7195 u82 82) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R (R Z7490 u88 88) u94 94),(R u65 Z62 65)⟩,⟨(R u15 Z768 15),Z4960,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6567,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4014 u38 38) u102 102),Z7648,(R Z268 u22 22)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5101,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4498,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6184 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4806 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6366 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3496,(R Z7221 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R (R (R Z7515 u88 88) u94 94) u104 104),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5005 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2050,(R Z5817 u106 106),Z2050,Z2050⟩,⟨(R Z2988 u26 26),Z6608,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4079,(R (R Z7705 u94 94) u104 104),(R u15 Z308 15)⟩,⟨Z1181,(R (R Z5159 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3185,(R Z6898 u116 116),Z3185,Z3185⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1423 90),(R Z5311 u20 20),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R Z7127 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z693,Z4854,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5672 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z6410,Z2750,Z2750⟩,⟨Z3555,(R Z7251 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R (R Z7309 u88 88) u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),Z4895,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),Z5728,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6483 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z178,Z3832,(R (R Z7550 u88 88) u104 104),Z178⟩,⟨Z965,(R Z5040 u106 106),Z965,Z965⟩,⟨(R Z2131 u106 106),Z5857,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6691 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z365,Z4182,(R Z7766 u116 116),Z365⟩,⟨(R u90 Z1271 90),(R Z5218 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2361,Z6120,Z2361,Z2361⟩,⟨(R Z3226 u94 94),Z6972,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z565,Z4733,Z565,Z565⟩,⟨Z1453,(R (R Z5473 u38 38) u102 102),Z1453,Z1453⟩,⟨(R u49 Z2548 49),Z6256,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R (R Z7174 u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7387,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),(R Z4926 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2883,Z6547,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R Z7614 u104 104),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z5062 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2149 44),Z5968,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3101,(R Z6734 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z406,Z4359,Z406,Z406⟩,⟨Z1349,(R Z5260 u20 20),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4769 u20 20),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1504,Z5507,Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z6298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,(R (R Z7202 u82 82) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R Z7500 u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z788 79),Z4965,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2003,(R (R Z5805 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u113 Z2943 113),Z6578,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4038,(R Z7667 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1132,Z5124,Z1132,Z1132⟩,⟨(R u44 Z2243 44),Z6022,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3151 127),(R Z6805 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R Z4518 u38 38) u102 102),Z459,Z459⟩,⟨Z1389,(R (R Z5292 u20 20) u106 106),Z1389,Z1389⟩,⟨(R u49 Z2509 49),(R Z6194 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z7093 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4811,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1617,(R (R Z5623 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u49 Z2707 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z7228 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R (R Z7520 u88 88) u94 94),(R u65 Z130 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5009,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2055 u36 36),Z5826,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2992,(R Z6620 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4087 u38 38) u102 102),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u15 Z320 15)⟩,⟨Z1202,(R (R Z5163 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2326,Z6064,Z2326,Z2326⟩,⟨Z3195,(R Z6905 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4610 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1428,Z5437,Z1428,Z1428⟩,⟨(R u113 Z2532 113),(R Z6227 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z7134 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z697,(R (R (R Z4869 u38 38) u102 102) u106 106),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5677 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6426,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3561,(R Z7256 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7319 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4901,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1799 100),(R Z5736 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2847 127),(R Z6500 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z182 100),Z3847,(R (R Z7561 u88 88) u116 116),(R u100 Z182 100)⟩,⟨Z1004,Z5045,Z1004,Z1004⟩,⟨(R u44 Z2137 44),Z5862,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),Z6698,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z374,(R (R (R Z4217 u20 20) u38 38) u102 102),(R Z7819 u104 104),Z374⟩,⟨(R u90 Z1317 90),(R Z5235 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2377,Z6132,Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z6999,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4740,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1464,(R (R Z5478 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2572 113),(R Z6266 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z7182 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7412 u94 94),(R u1 Z38 1)⟩,⟨(R u15 Z760 15),(R Z4933 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5793 u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6556,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z7633 u94 94),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),(R Z5072 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2153,Z5982,Z2153,Z2153⟩,⟨(R Z3120 u108 108),Z6742,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4438,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,(R Z5265 u20 20),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z7058,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R (R Z4777 u20 20) u106 106),Z618,Z618⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5591 u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2645 u116 116),Z6346,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3462,(R (R Z7206 u82 82) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R (R Z7505 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R u79 Z792 79),Z4988,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2024 u104 104),(R (R Z5809 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6591 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,(R Z4054 u20 20),(R Z7672 u104 104),Z284⟩,⟨Z1153,Z5134,Z1153,Z1153⟩,⟨(R u44 Z2249 44),Z6028,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3162 127),(R Z6835 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4530,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1394,(R (R Z5297 u20 20) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R Z6200 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7116,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z676,Z4835,Z676,Z676⟩,⟨Z1629,(R Z5637 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2731 113),(R Z6388 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R (R Z7235 u82 82) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z152,Z3795,(R (R Z7524 u88 88) u104 104),Z152⟩,⟨Z934,(R (R (R Z5022 u38 38) u102 102) u106 106),Z934,Z934⟩,⟨Z2087,(R Z5839 u106 106),Z2087,Z2087⟩,⟨(R u90 Z3004 90),(R Z6632 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4110,(R Z7729 u94 94),(R u79 Z335 79)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5173 u106 106),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2343,(R Z6091 u116 116),Z2343,Z2343⟩,⟨Z3200,(R Z6911 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R Z4650 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1432 90),(R (R Z5445 u38 38) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2536 113),(R Z6232 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z7151,Z3325,Z3325⟩⟩,⟨⟨Z708,(R (R Z4874 u38 38) u102 102),Z708,Z708⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R u86 Z2783 86),Z6446,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3579,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7333,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4910,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5741,Z1809,Z1809⟩,⟨Z2855,(R Z6530 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u100 Z187 100),Z3861,(R (R Z7565 u88 88) u116 116),(R u100 Z187 100)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5051,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2141,Z5915,Z2141,Z2141⟩,⟨Z3071,(R Z6704 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z380,(R Z4238 u20 20),(R Z7829 u104 104),Z380⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5244 u20 20),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6146,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),(R Z7037 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z594,Z4748,Z594,Z594⟩,⟨Z1470,(R Z5491 u106 106),Z1470,Z1470⟩,⟨Z2594,Z6278,Z2594,Z2594⟩,⟨Z3418,(R (R Z7188 u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨(R u15 Z764 15),Z4954,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R Z6560 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R Z3982 u20 20),(R Z7642 u94 94),(R u65 Z239 65)⟩,⟨(R u86 Z1112 86),(R Z5095 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨Z3124,(R (R Z6757 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4470,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R (R (R Z5278 u20 20) u38 38) u102 102) u106 106),Z1369,Z1369⟩,⟨(R u44 Z2465 44),(R (R Z6177 u82 82) u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3263 127),(R Z7075 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4783 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5602,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),(R (R Z6359 u88 88) u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3489,(R (R Z7211 u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7510 u88 88),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4997,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R (R Z5813 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2961,Z6598,Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z4070,(R Z7693 u94 94),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),Z5144,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2258 44),(R Z6034 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3166 127),(R Z6865 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4542,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,(R Z5307 u20 20),Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z6210 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z7120 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,(R (R Z4850 u38 38) u102 102),Z689,Z689⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5656 u106 106),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2739 113),(R Z6396 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3546,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3811,(R Z7529 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z949,(R (R Z5026 u38 38) u102 102),Z949,Z949⟩,⟨Z2104,(R Z5843 u106 106),Z2104,Z2104⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7750 u104 104),(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),Z5189,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2348,(R Z6104 u82 82),Z2348,Z2348⟩,⟨Z3209,(R Z6916 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z543 79),(R Z4666 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1436 90),Z5452,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2540 113),(R Z6240 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,(R Z7157 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z718 u94 94),(R Z4883 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1736 u36 36),(R (R (R Z5718 u38 38) u102 102) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u86 Z2797 86),Z6455,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3591,(R (R Z7280 u82 82) u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,(R (R Z7291 u82 82) u116 116),(R u1 Z5 1)⟩,⟨(R Z723 u94 94),Z4890,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1786 u36 36),(R (R Z5723 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2824 63),Z6470,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z175,Z3829,(R (R Z7546 u88 88) u104 104),Z175⟩,⟨Z961,(R Z5037 u106 106),Z961,Z961⟩,⟨Z2122,(R Z5850 u106 106),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6670,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z356,Z4158,(R Z7756 u116 116),Z356⟩,⟨(R u90 Z1265 90),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,(R Z6114 u88 88),Z2355,Z2355⟩,⟨Z3220,(R Z6955 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),Z4714,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1445,Z5460,Z1445,Z1445⟩,⟨(R u49 Z2545 49),(R Z6250 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3373,(R Z7170 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7361,(R u65 Z29 65)⟩,⟨(R u79 Z752 79),Z4920,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5750,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2872,(R Z6542 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7596,(R u1 Z200 1)⟩,⟨(R Z1044 u22 22),(R Z5058 u20 20),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2146,(R Z5962 u82 82),Z2146,Z2146⟩,⟨(R u44 Z3087 44),Z6712,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4354,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,(R Z5255 u20 20),Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6158 u116 116),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z608,Z4757,Z608,Z608⟩,⟨(R Z1497 u94 94),Z5504,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2608 49),Z6288,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3446,(R Z7198 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R Z7491 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z785 79),Z4962,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1978,(R (R Z5802 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u49 Z2930 49),Z6568,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4018,(R Z7649 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5116,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2238 u108 108),Z6016,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3136 63),(R Z6802 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4502,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R (R Z5283 u20 20) u38 38) u102 102),Z1381,Z1381⟩,⟨(R Z2503 u108 108),(R Z6186 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7085 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4807,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5619 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6368 u88 88),Z2700,Z2700⟩,⟨Z3498,(R (R Z7224 u82 82) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R Z7516 u88 88) u94 94),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5006,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5819 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2989 u26 26),Z6616,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4080,(R Z7708 u94 94),(R u15 Z309 15)⟩,⟨Z1190,(R (R Z5160 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2300,(R Z6046 u88 88),Z2300,Z2300⟩,⟨Z3186,Z6900,Z3186,Z3186⟩⟩,⟨⟨Z496,(R (R (R Z4594 u38 38) u102 102) u106 106),Z496,Z496⟩,⟨(R u90 Z1424 90),(R Z5312 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R Z7130 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z694,Z4855,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z6412,Z2753,Z2753⟩,⟨Z3557,(R Z7253 u82 82),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z7310 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),Z4898,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),(R Z5732 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2840 127),Z6488,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z179,Z3842,(R (R Z7551 u88 88) u104 104),Z179⟩,⟨Z966,(R Z5041 u106 106),Z966,Z966⟩,⟨(R Z2133 u106 106),Z5858,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6692 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z366,Z4186,(R Z7767 u116 116),Z366⟩,⟨Z1277,(R Z5219 u20 20),Z1277,Z1277⟩,⟨Z2364,Z6124,Z2364,Z2364⟩,⟨(R Z3227 u94 94),(R (R Z6985 u94 94) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z567,(R Z4734 u20 20),Z567,Z567⟩,⟨Z1454,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1454,Z1454⟩,⟨(R u49 Z2549 49),Z6260,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7176 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R (R Z7400 u88 88) u94 94),Z35⟩,⟨(R u79 Z757 79),(R (R (R Z4928 u20 20) u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R (R Z5790 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2884,Z6548,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R Z7617 u104 104),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2150 44),Z5970,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3110,(R Z6737 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z411 1),Z4360,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1350,(R (R Z5261 u20 20) u106 106),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6163,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7051 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4772 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z6310,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R (R Z7203 u82 82) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R (R Z7501 u88 88) u94 94),(R u65 Z70 65)⟩,⟨(R u79 Z789 79),Z4980,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2015,(R (R Z5806 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6580,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z4040,(R Z7669 u104 104),Z275⟩,⟨Z1136,Z5127,Z1136,Z1136⟩,⟨(R u44 Z2245 44),Z6024,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3152 127),Z6817,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,(R (R Z4519 u38 38) u102 102),Z460,Z460⟩,⟨Z1390,(R (R Z5294 u20 20) u106 106),Z1390,Z1390⟩,⟨(R u49 Z2510 49),(R Z6195 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7094 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4827,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1621,(R (R Z5624 u38 38) u102 102),Z1621,Z1621⟩,⟨(R u49 Z2718 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3517,(R (R Z7231 u82 82) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3774,(R (R Z7521 u88 88) u94 94),Z139⟩,⟨(R (R Z887 u20 20) u22 22),Z5010,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5827,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u90 Z2995 90),Z6622,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4098,(R (R Z7716 u94 94) u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5164 u38 38) u102 102),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨Z3196,(R Z6907 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4615 u38 38) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1429,Z5439,Z1429,Z1429⟩,⟨(R u113 Z2533 113),(R Z6228 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨Z702,(R (R Z4870 u38 38) u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5678 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6438 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3572,(R (R Z7269 u82 82) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7321 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4903,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1800 100),(R Z5737 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2849 127),(R Z6518 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3848,(R Z7562 u88 88),(R u100 Z183 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5046,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u44 Z2138 44),Z5869,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),Z6700,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z375,(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7822 u104 104),Z375⟩,⟨(R u90 Z1318 90),(R Z5236 u20 20),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R Z7018 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4742 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1465,(R (R Z5479 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2573 113),(R Z6268 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R Z7184 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7413,(R u1 Z39 1)⟩,⟨(R u15 Z761 15),(R Z4934 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R (R Z5794 u38 38) u102 102),Z1912,Z1912⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6557 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3974,(R Z7634 u94 94),(R u65 Z232 65)⟩,⟨(R u86 Z1058 86),Z5090,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2154,Z5983,Z2154,Z2154⟩,⟨(R (R Z3121 u108 108) u116 116),Z6747,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4454,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R Z5266 u20 20),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7062,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4780 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5595,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2652,(R Z6350 u88 88),Z2652,Z2652⟩,⟨Z3463,(R (R Z7207 u82 82) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7506 u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4989,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R (R Z5810 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6592 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4061,Z7676,(R u86 Z285 86)⟩,⟨Z1154,Z5136,Z1154,Z1154⟩,⟨(R u44 Z2252 44),Z6030,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3163 127),(R Z6837 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z481,Z4532,Z481,Z481⟩,⟨Z1400,(R Z5299 u20 20),Z1400,Z1400⟩,⟨(R u49 Z2516 49),(R Z6202 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),Z7117,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z677,Z4838,Z677,Z677⟩,⟨Z1630,Z5650,Z1630,Z1630⟩,⟨(R u113 Z2732 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z7236 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z7525 u88 88),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5023 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2089,(R Z5840 u106 106),Z2089,Z2089⟩,⟨(R u90 Z3006 90),(R Z6640 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4114,(R (R Z7730 u94 94) u116 116),(R u79 Z340 79)⟩,⟨Z1235,(R Z5174 u106 106),Z1235,Z1235⟩,⟨Z2344,(R Z6092 u116 116),Z2344,Z2344⟩,⟨Z3201,(R Z6913 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z524 15),(R Z4657 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1433 90),(R Z5447 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2537 113),Z6234,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7154 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z710,(R (R Z4875 u38 38) u102 102),Z710,Z710⟩,⟨(R (R Z1733 u36 36) u38 38),Z5704,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u86 Z2788 86),(R Z6451 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3582,(R (R Z7276 u82 82) u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7355 u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R (R Z4912 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5743,Z1817,Z1817⟩,⟨Z2859,Z6534,Z2859,Z2859⟩⟩,⟨⟨Z188,Z3866,(R Z7566 u88 88),Z188⟩,⟨(R (R Z1021 u88 88) u116 116),Z5052,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2142,(R Z5943 u116 116),Z2142,Z2142⟩,⟨Z3075,(R Z6706 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z390,(R Z4242 u20 20),(R Z7837 u116 116),Z390⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5245 u20 20),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6147,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z599,Z4749,Z599,Z599⟩,⟨Z1471,Z5495,Z1471,Z1471⟩,⟨(R u49 Z2595 49),Z6280,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3420,(R Z7190 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z7451,(R u1 Z43 1)⟩,⟨(R u15 Z765 15),Z4955,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2914 49),Z6562,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z244,Z3992,Z7644,Z244⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5098,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2191 44),Z5992,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3125 63),(R Z6794 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4478 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1370,Z1370⟩,⟨Z2478,(R (R Z6178 u82 82) u88 88),Z2478,Z2478⟩,⟨Z3264,(R Z7079 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z643,Z4800,Z643,Z643⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5604,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6362 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3491,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7511 u88 88),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5001,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2038,(R (R Z5814 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2965,Z6599,Z2965,Z2965⟩⟩,⟨⟨Z300,Z4074,(R (R Z7694 u94 94) u116 116),Z300⟩,⟨(R Z1177 u88 88),Z5146,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2261 44),(R Z6035 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨(R Z485 u26 26),Z4544,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5308 u20 20),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6212 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z690,Z4851,Z690,Z690⟩,⟨(R Z1655 u94 94),Z5657,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),(R Z6398 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3547,(R (R Z7246 u82 82) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3813,(R Z7530 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z950,(R (R Z5027 u38 38) u102 102),Z950,Z950⟩,⟨Z2107,(R Z5845 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6662 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4146,(R (R Z7751 u104 104) u116 116),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),Z5192,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨Z3211,(R Z6947 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z544 79),(R Z4670 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1437,(R (R Z5455 u38 38) u102 102),Z1437,Z1437⟩,⟨Z2541,Z6242,Z2541,Z2541⟩,⟨Z3355,Z7159,Z3355,Z3355⟩⟩,⟨⟨Z719,(R Z4885 u106 106),Z719,Z719⟩,⟨(R Z1737 u38 38),(R (R Z5719 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2800 u102 102),Z6456,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3593,(R Z7281 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7292 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),Z4891,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),(R (R Z5724 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),Z6472,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z176 100),Z3830,(R (R Z7548 u88 88) u104 104),(R u100 Z176 100)⟩,⟨Z963,(R Z5038 u106 106),Z963,Z963⟩,⟨Z2125,(R Z5852 u106 106),Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6672,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z357,Z4170,Z7758,Z357⟩,⟨(R u90 Z1267 90),(R (R Z5215 u20 20) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R Z6116 u88 88),Z2358,Z2358⟩,⟨Z3224,(R Z6957 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z556 79),Z4722,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6252 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7171 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7379 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R Z4922 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5751,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2875,(R Z6544 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z201 1),Z3879,Z7604,(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z5060 u20 20),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2147 44),(R Z5964 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3088 44),(R Z6720 u94 94),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4356,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,(R Z5257 u20 20),Z1343,Z1343⟩,⟨Z2401,(R Z6159 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7047 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z612,(R (R Z4759 u38 38) u102 102),Z612,Z612⟩,⟨Z1499,Z5505,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6290,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R (R Z7199 u82 82) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R (R Z7494 u88 88) u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z786 79),Z4963,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,(R (R Z5803 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6572,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4034,Z7650,(R (R Z271 u22 22) u38 38)⟩,⟨Z1129,(R (R Z5118 u38 38) u102 102),Z1129,Z1129⟩,⟨(R Z2240 u108 108),(R Z6018 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3137 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4506,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R (R Z5284 u20 20) u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2504 u104 104),(R Z6188 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4809,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5621 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6372 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3500,(R Z7226 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R (R Z7518 u88 88) u94 94),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5007,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5824,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2990 u26 26),(R Z6618 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4085 u38 38) u102 102),(R (R Z7712 u94 94) u104 104),(R u15 Z314 15)⟩,⟨Z1191,(R (R Z5161 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2318,Z6056,Z2318,Z2318⟩,⟨Z3192,(R Z6901 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1425,Z5431,Z1425,Z1425⟩,⟨(R u113 Z2530 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3316,Z7131,Z3316,Z3316⟩⟩,⟨⟨Z695,Z4857,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5674 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,Z6414,Z2764,Z2764⟩,⟨Z3559,(R (R Z7254 u82 82) u116 116),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R Z7313 u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4899,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1797 100),(R Z5734 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2841 127),Z6490,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3843,(R Z7553 u88 88),(R u100 Z180 100)⟩,⟨Z967,Z5043,Z967,Z967⟩,⟨(R Z2134 u106 106),Z5859,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z6694,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z369,(R Z4210 u20 20),Z7768,Z369⟩,⟨Z1280,(R Z5220 u20 20),Z1280,Z1280⟩,⟨Z2367,(R Z6126 u94 94),Z2367,Z2367⟩,⟨(R Z3228 u94 94),(R Z6988 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z579,Z4736,Z579,Z579⟩,⟨Z1455,(R (R Z5475 u38 38) u102 102),Z1455,Z1455⟩,⟨(R u49 Z2550 49),Z6262,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R Z7178 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7401 u88 88),(R u1 Z36 1)⟩,⟨Z758,(R (R Z4930 u20 20) u106 106),Z758,Z758⟩,⟨(R Z1894 u38 38),(R (R Z5791 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6554,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R Z7631 u116 116),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),(R (R Z5066 u20 20) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2151 44),Z5978,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6738,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R Z5262 u20 20),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6164,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7052 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4773 u20 20),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,Z5587,Z1516,Z1516⟩,⟨(R u113 Z2635 113),Z6316,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7502 u88 88),Z88⟩,⟨(R u79 Z790 79),(R (R Z4982 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2016,(R (R Z5807 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6588,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4042,(R (R Z7670 u104 104) u116 116),(R u86 Z276 86)⟩,⟨Z1141,(R (R Z5129 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u44 Z2246 44),Z6026,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3153 127),(R Z6818 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z470,(R (R Z4520 u38 38) u102 102),Z470,Z470⟩,⟨Z1392,(R (R Z5295 u20 20) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2511 49),(R Z6196 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7106,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4829 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1624,Z5626,Z1624,Z1624⟩,⟨(R u49 Z2719 49),(R Z6378 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7232 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7522 u88 88),Z141⟩,⟨(R (R Z889 u22 22) u26 26),Z5011,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u90 Z2998 90),Z6624,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4100,(R Z7722 u94 94),(R u79 Z331 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5166,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2330,Z6080,Z2330,Z2330⟩,⟨Z3197,(R Z6909 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z512,Z4634,Z512,Z512⟩,⟨Z1430,Z5440,Z1430,Z1430⟩,⟨(R u113 Z2534 113),(R Z6230 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩,⟨⟨Z704,(R (R Z4872 u38 38) u102 102),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5679 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6440 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,(R (R Z7272 u82 82) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7331,(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4906,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1801 100),Z5739,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2850 127),(R (R Z6522 u94 94) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3849,(R Z7563 u88 88),(R u100 Z185 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5047,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u44 Z2139 44),Z5872,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),(R Z6702 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z377,(R (R (R Z4219 u20 20) u38 38) u102 102),(R (R Z7827 u104 104) u116 116),Z377⟩,⟨(R u90 Z1324 90),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z7020 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z586,Z4745,Z586,Z586⟩,⟨Z1468,(R (R Z5480 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u113 Z2575 113),Z6270,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R (R Z7185 u82 82) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R Z7423 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R Z4935 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,(R (R Z5795 u38 38) u102 102),Z1913,Z1913⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6558 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3976,(R Z7639 u94 94),(R u65 Z237 65)⟩,⟨Z1063,Z5091,Z1063,Z1063⟩,⟨Z2155,Z5984,Z2155,Z2155⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6750 u82 82) u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4458,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5267 u20 20),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7067,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4781 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,(R (R Z5599 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2658,(R Z6354 u88 88),Z2658,Z2658⟩,⟨Z3465,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R Z7508 u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z794 79),Z4991,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2027 u104 104),(R (R Z5811 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z6594,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4063,Z7677,(R u86 Z287 86)⟩,⟨Z1167,(R (R Z5139 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2254 44),Z6031,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3164 127),Z6842,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4538,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1401,(R Z5300 u20 20),Z1401,Z1401⟩,⟨(R u49 Z2517 49),(R Z6204 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),(R Z7118 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z683,(R (R Z4840 u38 38) u102 102),Z683,Z683⟩,⟨Z1631,Z5651,Z1631,Z1631⟩,⟨(R u113 Z2733 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R Z7237 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3800,(R Z7527 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R (R Z5024 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2095,(R Z5841 u106 106),Z2095,Z2095⟩,⟨(R u90 Z3009 90),(R (R Z6644 u104 104) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4118,(R (R Z7731 u94 94) u116 116),(R u79 Z341 79)⟩,⟨Z1254,(R Z5177 u106 106),Z1254,Z1254⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨Z3203,(R (R Z6914 u82 82) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R Z4658 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1434 90),Z5450,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2538 113),Z6236,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R (R Z7155 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z712,Z4877,Z712,Z712⟩,⟨(R (R Z1734 u36 36) u38 38),Z5707,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u86 Z2792 86),Z6453,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3585,(R (R Z7277 u82 82) u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7356,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R Z4914 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1848 100),Z5747,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2860,Z6536,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3868,Z7568,Z194⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5053,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2143,Z5955,Z2143,Z2143⟩,⟨(R u44 Z3079 44),(R Z6707 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4328,Z7839,(R Z400 u88 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5247 u20 20),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2397 u106 106),Z6148,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,Z4750,Z602,Z602⟩,⟨(R Z1494 u94 94),Z5496,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2597 49),(R Z6282 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7192 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R Z7470 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),(R (R Z4957 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z6563,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z4006,(R Z7645 u104 104),Z247⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5099,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2229,Z5994,Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R (R Z6795 u88 88) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4482,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1371,Z1371⟩,⟨Z2496,(R (R Z6180 u82 82) u88 88),Z2496,Z2496⟩,⟨(R u63 Z3265 63),Z7081,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4802,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5605,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6363 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3493,(R (R Z7213 u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R (R Z7512 u88 88) u94 94),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5003 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2039,(R (R Z5815 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2977,Z6600,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z302 15),Z4077,(R Z7695 u94 94),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),(R (R Z5157 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6036 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3177,(R Z6884 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z486,Z4546,Z486,Z486⟩,⟨(R u90 Z1421 90),(R Z5309 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2526 113),(R Z6218 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z691,(R Z4852 u106 106),Z691,Z691⟩,⟨(R (R Z1656 u88 88) u94 94),Z5659,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2744 113),(R Z6399 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3551,(R Z7249 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z3817,(R (R Z7532 u88 88) u104 104),Z172⟩,⟨Z951,(R (R Z5028 u38 38) u102 102),Z951,Z951⟩,⟨Z2108,(R Z5846 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6663 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R (R Z4153 u38 38) u102 102),(R Z7752 u104 104),Z349⟩,⟨(R Z1260 u26 26),(R Z5209 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨Z3214,(R (R Z6948 u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z545 79),Z4678,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1438,Z5456,Z1438,Z1438⟩,⟨(R u49 Z2542 49),Z6244,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7160 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u94 94),(R Z4886 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5720 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2806,Z6460,Z2806,Z2806⟩,⟨Z3595,(R Z7282 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30853 ok30853)
