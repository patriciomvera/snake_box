import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s21976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6198808653873847435288) (lf 90117) (lf 90117)) (node (lf 352291) (lf 14966423564) (lf 352291) (lf 352291)) (node (lf 138003407855819) (lf 11140644902) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609204256988)) (node (node (lf 9887652990688889487364) (lf 1116978477548437532) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 16375513183) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315693637) (lf 134153975529546) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 46731190509573) (lf 1116987273641459756) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004372998078618) (lf 801717702841434120) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 110620845065368920025317422) (lf 3293515)) (node (node (lf 8043618171440365453450) (lf 1117009263874179136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16107815056) (lf 801717706465624076) (lf 16107815056) (lf 16107815056)) (lf 7986798679) (lf 3416479))) (node (node (node (lf 873778601320824964) (lf 783709904489005080) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 100617059377319) (lf 105013293137940) (lf 100617059377319) (lf 100617059377319)) (node (lf 68725987057693) (lf 801734199140040746) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 1140973579) (lf 1134992876326617116) (lf 1140973579) (lf 1140973579)) (node (lf 12550824083) (lf 12819300422) (lf 12550824083) (lf 12550824083)) (node (lf 66527500754985) (lf 1062947375842623538) (lf 66527500754985) (lf 66527500754985)) (lf 3260715)) (node (node (lf 14295474325) (lf 1080959575597252654) (lf 14295474325) (lf 14295474325)) (node (lf 516155) (lf 1062942977795899400) (lf 516155) (lf 516155)) (lf 1657386792662171752) (lf 3440987)) (node (node (lf 121506572230805) (lf 14362083414) (lf 121506572230805) (lf 121506572230805)) (node (lf 8929188018558074372242) (lf 91269397528596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1693423836756623476) (lf 107213927219244))) (node (node (node (lf 4764852231) (lf 1116976278525444120) (lf 4764852231) (lf 4764852231)) (node (lf 12416524455) (lf 1004418176765280294) (lf 12416524455) (lf 12416524455)) (node (lf 778327) (lf 120958225186866) (lf 778327) (lf 778327)) (lf 8658034753)) (node (node (lf 7600842263877932630150) (lf 7822257249148155150376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503480342) (lf 134153237332028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16846250187) (lf 129754720993384) (lf 16846250187) (lf 16846250187)) (lf 3359035)) (node (node (lf 14429905047) (lf 927843783054721082) (lf 14429905047) (lf 14429905047)) (node (lf 1459221260487139394) (lf 12348522504) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16443662547) (lf 3342691)) (node (node (lf 188431) (lf 1117009263874277460) (lf 188431) (lf 188431)) (node (lf 14295916693) (lf 129752305074196) (lf 14295916693) (lf 14295916693)) (lf 16980599019) (lf 131954482479200))) (node (node (node (lf 2885902347) (lf 7600842270470639566876) (lf 2885902347) (lf 2885902347)) (node (lf 1053937981860438154) (lf 1564740) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 876579) (lf 14764703804) (lf 876579) (lf 876579)) (lf 3326211)) (node (node (lf 3422740499) (lf 1116985074618466344) (lf 3422740499) (lf 3422740499)) (node (lf 12416639145) (lf 129749620613190) (lf 12416639145) (lf 12416639145)) (node (lf 139104396091621) (lf 1098993765584617540) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 1269787) (lf 9298113878533520130106) (lf 1269787) (lf 1269787)) (node (lf 1053962173398212802) (lf 7748299120674179547148) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 139104933028083) (lf 3506545)) (node (node (lf 1318945) (lf 122605478772744) (lf 1318945) (lf 1318945)) (node (lf 1761493) (lf 945837291111743508) (lf 1761493) (lf 1761493)) (lf 68727329235005) (lf 95667175669776)))) (node (node (node (node (lf 155659) (lf 7600761203478323494936) (lf 155659) (lf 155659)) (node (lf 15369347241) (lf 1098983321835044876) (lf 15369347241) (lf 15369347241)) (node (lf 9224371956933029675162) (lf 91264163217446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007727)) (node (node (lf 95118293049483) (lf 10469769244) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 97862910771250) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007269) (lf 14764802140) (lf 2007269) (lf 2007269)) (lf 3490077)) (node (node (lf 10182981046450943836164) (lf 117659287601196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 1098955282677071880) (lf 35738222026781) (lf 35738222026781)) (lf 16175194287) (lf 3490127)) (node (node (lf 33537051025421) (lf 131948912312384) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834460741651) (lf 990893082487259148) (lf 47834460741651) (lf 47834460741651)) (lf 16712130775) (lf 3383707))) (node (node (node (lf 4630585349) (lf 7822257240352062128152) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 945860935041040404) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510733455517) (lf 909820588183748650) (lf 121510733455517) (lf 121510733455517)) (lf 2023647)) (node (node (lf 5301723147) (lf 6862963506918730334248) (lf 5301723147) (lf 5301723147)) (node (lf 12416606357) (lf 122609640865874) (lf 12416606357) (lf 12416606357)) (node (lf 13282196222757368004648) (lf 1062947375842918450) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359023)) (node (node (lf 3691192343) (lf 1080959575597514798) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 491528) (lf 1564855) (lf 1564855)) (lf 16175194349) (lf 3318163)) (node (node (lf 121506840682637) (lf 138553095848026) (lf 121506840682637) (lf 121506840682637)) (node (lf 51132995625029) (lf 765693305211404308) (lf 51132995625029) (lf 51132995625029)) (lf 16712130805) (lf 12482797626))) (node (node (node (lf 91269532598407) (lf 6862945485923151052828) (lf 91269532598407) (lf 91269532598407)) (node (lf 90068884532267570048622626) (lf 1099000915765919782) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1827023) (lf 1507396) (lf 1827023) (lf 1827023)) (lf 17249050873)) (node (node (lf 1224988445433233416) (lf 954855485616947240) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 111063492804676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1941613) (lf 129749620391996) (lf 1941613) (lf 1941613)) (lf 3506491)) (node (node (lf 18143619751945) (lf 1116994970222854202) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940565910645915652) (lf 111055641018376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315699) (lf 3178861)) (node (node (lf 1319055) (lf 981902372954128470) (lf 1319055) (lf 1319055)) (node (lf 14832803989) (lf 101165002358804) (lf 14832803989) (lf 14832803989)) (lf 16846315707) (lf 6862891436130552741904))) (node (node (node (lf 10403029131) (lf 9297978754052024352796) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 778310) (lf 33538124898317) (lf 33538124898317)) (node (lf 1990885) (lf 573508) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 1062960569982378058) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135039063399416036) (lf 129749620686916) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260741)) (node (node (lf 6107144219) (lf 9298276008120105762874) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 93467883945996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028069) (lf 3277173)) (node (node (lf 6509830173) (lf 105015306240008) (lf 6509830173) (lf 6509830173)) (node (lf 1745049) (lf 1098959680724041748) (lf 1745049) (lf 1745049)) (lf 139105067245805) (lf 9664200720)))) (node (node (node (node (lf 1138821) (lf 6346436649659320827928) (lf 1138821) (lf 1138821)) (node (lf 1876141) (lf 9932890132) (lf 1876141) (lf 1876141)) (node (lf 53332555817045) (lf 11408998442) (lf 53332555817045) (lf 53332555817045)) (lf 909375)) (node (node (lf 95118293049477) (lf 7896161312436369653788) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 945860937054306354) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7047274567) (lf 16375513192) (lf 7047274567) (lf 7047274567)) (lf 3440927)) (node (node (lf 10537312403) (lf 138550008840236) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 81367887151112) (lf 68723570860061) (lf 68723570860061)) (lf 16040911023) (lf 3293523)) (node (node (lf 33537050976269) (lf 1135039055815114816) (lf 33537050976269) (lf 33537050976269)) (node (lf 102158438002440724053245970) (lf 909804095509397516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781975) (lf 3539327))) (node (node (node (lf 10000375941) (lf 83569326686232) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 1062930883168428052) (lf 127005875298439) (lf 127005875298439)) (node (lf 121510666338460) (lf 990885382684442666) (lf 121510666338460) (lf 121510666338460)) (lf 9445859000902036996286)) (node (node (lf 9731956871) (lf 9297933724652820332584) (lf 9731956871) (lf 9731956871)) (node (lf 16443138197) (lf 134155385372788) (lf 16443138197) (lf 16443138197)) (node (lf 7315742763) (lf 12348883004) (lf 7315742763) (lf 7315742763)) (lf 3227955)) (node (node (lf 10268893331) (lf 12214337590) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 14093533192) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7852679251) (lf 3473761)) (node (node (lf 990879889489084564) (lf 138554572243056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734814781461) (lf 97866467393556) (lf 46734814781461) (lf 46734814781461)) (lf 17249018041) (lf 1597504))) (node (node (node (lf 9739988966106397196292) (lf 756690505747988508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218878664843) (lf 1098983323848310826) (lf 96218878664843) (lf 96218878664843)) (node (lf 12987084341976450695200) (lf 14765457500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162371)) (node (node (lf 9731956877) (lf 116559507521576) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 129757338239044) (lf 135801968418983) (lf 135801968418983)) (node (lf 110016824881924623630630956) (lf 1099008059235991612) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3326269)) (node (node (lf 1261025489527685128) (lf 117660227125306) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12027736550504384708614) (lf 134148203773960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68727597867123) (lf 3342701)) (node (node (lf 1269903) (lf 1135039055815114848) (lf 1269903) (lf 1269903)) (node (lf 65426781003847) (lf 1098979474081218580) (lf 65426781003847) (lf 65426781003847)) (lf 9298289549712696230074) (lf 9297861653864642740240))) (node (node (node (lf 13624270987) (lf 837755299040804892) (lf 13624270987) (lf 13624270987)) (node (lf 1351139265865949196) (lf 14966997074) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1990891) (lf 852036) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 14161207443) (lf 7822257251347178405932) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424628641944) (lf 1098993770618060882) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1135037413930598572) (lf 1098993765584797778) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211591)) (node (node (lf 10537361547) (lf 14630469696) (lf 10537361547) (lf 10537361547)) (node (lf 61028197523471) (lf 9395732492) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461525) (lf 3424633)) (node (node (lf 4362346513) (lf 14965833736) (lf 4362346513) (lf 4362346513)) (node (lf 51133398278219) (lf 9002956945263654748180) (lf 51133398278219) (lf 51133398278219)) (lf 141304224719069) (lf 1134986279256588304)))) (node (node (node (node (lf 1204359) (lf 756688306724732952) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 122607895740436) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133398294557) (lf 120957688315946) (lf 51133398294557) (lf 51133398294557)) (lf 2105583)) (node (node (lf 774704907479523466) (lf 9298113862040845713436) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11289920815357025861650) (lf 12819300412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16040911015) (lf 1062947375842558002) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 10537345173) (lf 1135001672419639340) (lf 10537345173) (lf 10537345173)) (node (lf 68723570745373) (lf 1098959680723648520) (lf 68723570745373) (lf 68723570745373)) (lf 62129856946281) (lf 3473751)) (node (node (lf 85837127537679366701088780) (lf 119860995244116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 133605361377491) (lf 1062926485121695756) (lf 133605361377491) (lf 133605361377491)) (lf 2039929) (lf 107213658783784))) (node (node (node (lf 1006706695) (lf 10201333784) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999046) (lf 12819152934) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 138553297895580) (lf 11945869362) (lf 138553297895580) (lf 138553297895580)) (lf 8658067553)) (node (node (lf 13892706443) (lf 6863008542915004121128) (lf 13892706443) (lf 13892706443)) (node (lf 134152768077972) (lf 122609103093820) (lf 134152768077972) (lf 134152768077972)) (node (lf 15906726091) (lf 134152767569988) (lf 15906726091) (lf 15906726091)) (lf 3359031)) (node (node (lf 12282159251) (lf 12214599734) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 97861098684424) (lf 614467) (lf 614467)) (lf 8255332403) (lf 3162467)) (node (node (lf 270359) (lf 981897974907617358) (lf 270359) (lf 270359)) (node (lf 64327672045589) (lf 111060607123476) (lf 64327672045589) (lf 64327672045589)) (lf 8389615675) (lf 136352529055808))) (node (node (node (lf 1812045835) (lf 774704904257503260) (lf 1812045835) (lf 1812045835)) (node (lf 129205167055019) (lf 516156) (lf 129205167055019) (lf 129205167055019)) (node (lf 942181) (lf 557116) (lf 942181) (lf 942181)) (lf 3227907)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 115455096930374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13429788193594314358828) (lf 1062960569982206020) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440961)) (node (node (lf 10805780629) (lf 138550948364346) (lf 10805780629) (lf 10805780629)) (node (lf 12175256455500754599946) (lf 6567707499954620760076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13724936103172250681444) (lf 3408241)) (node (node (lf 1564823) (lf 14965792828) (lf 1564823) (lf 1564823)) (node (lf 16577650899) (lf 1062930883168141332) (lf 16577650899) (lf 16577650899)) (lf 70926889558125) (lf 774698305040252944))) (node (node (node (lf 7453250302387237781643) (lf 10469507100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 1564776) (lf 15906218125) (lf 15906218125)) (node (lf 7315726437) (lf 14093533254) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 11543248940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1098999268176199772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584211047) (lf 3342663)) (node (node (lf 14698111123) (lf 16912449600) (lf 14698111123) (lf 14698111123)) (node (lf 1071978770998050958) (lf 9396092940) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147507) (lf 3187075)) (node (node (lf 10805813393) (lf 134153237331976) (lf 10805813393) (lf 10805813393)) (node (lf 138003542139091) (lf 93469628776486) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975724) (lf 131951059927056))))) (node (node (node (node (node (lf 155653) (lf 6862891440528599253016) (lf 155653) (lf 155653)) (node (lf 417827) (lf 105015709630476) (lf 417827) (lf 417827)) (node (lf 138003407855771) (lf 129753513033766) (lf 138003407855771) (lf 138003407855771)) (lf 1056887)) (node (node (lf 9887652997285959254020) (lf 1134992876326354972) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 16376389748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852564549) (lf 120960372670546) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 10182728842672787832836) (lf 1135001672419377196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998013082) (lf 101164465094664) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16175194347) (lf 3342667)) (node (node (lf 1286173) (lf 1135023662652096576) (lf 1286173) (lf 1286173)) (node (lf 1728595) (lf 101164465487884) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 3506557))) (node (node (node (lf 1089541) (lf 9297942723055982067736) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 81370236370964) (lf 96218610196615) (lf 96218610196615)) (node (lf 68725718556701) (lf 101166478819370) (lf 68725718556701) (lf 68725718556701)) (lf 2056415)) (node (node (lf 1140973575) (lf 9150666010240467468316) (lf 1140973575) (lf 1140973575)) (node (lf 16308986035) (lf 14966784070) (lf 16308986035) (lf 16308986035)) (node (lf 66528037642341) (lf 1062947375842639922) (lf 66528037642341) (lf 66528037642341)) (lf 3309867)) (node (node (lf 7822122132367603810436) (lf 1116988373153087534) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516151) (lf 1098971775351734280) (lf 516151) (lf 516151)) (lf 1657395039200723052) (lf 3539291)) (node (node (lf 121506572230797) (lf 138552827412566) (lf 121506572230797) (lf 121506572230797)) (node (lf 8929206032956583854226) (lf 93468420816916) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1693419988264583272) (lf 1116999921515298860))) (node (node (node (lf 4765048839) (lf 9298239960631389061144) (lf 4765048839) (lf 4765048839)) (node (lf 12349415590) (lf 1004423674323501094) (lf 12349415590) (lf 12349415590)) (node (lf 778319) (lf 11946229810) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 1187857) (lf 837761896110571560) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 134155384815676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16846250155) (lf 134152767570024) (lf 16846250155) (lf 16846250155)) (lf 3391803)) (node (node (lf 7896026202252887867526) (lf 954865381221597242) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1459212463387459588) (lf 120958627840008) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16577880275) (lf 3178857)) (node (node (lf 86441664369572614215221262) (lf 1135023662652194900) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 134705007206611) (lf 134150351650836) (lf 134705007206611) (lf 134705007206611)) (lf 16980599003) (lf 684626312492679184))) (node (node (node (lf 5033385995) (lf 7822203199355556839452) (lf 5033385995) (lf 5033385995)) (node (lf 1053944578930204810) (lf 778308) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 106994141370981130044981282) (lf 852028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 3422773267) (lf 783720897457799212) (lf 3422773267) (lf 3422773267)) (node (lf 12416639129) (lf 134153237332038) (lf 12416639129) (lf 12416639129)) (node (lf 132507057823917) (lf 120953259130948) (lf 132507057823917) (lf 132507057823917)) (lf 3178821)) (node (node (lf 1946378259) (lf 1080966172667281466) (lf 1946378259) (lf 1946378259)) (node (lf 981897982089117834) (lf 666609717644263436) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712114419) (lf 3539313)) (node (node (lf 2214830105) (lf 1564680) (lf 2214830105) (lf 2214830105)) (node (lf 2040023) (lf 990873288056537108) (lf 2040023) (lf 2040023)) (lf 68726792364093) (lf 837748699823554576)))) (node (node (node (node (lf 548875) (lf 7822122132363240767512) (lf 548875) (lf 548875)) (node (lf 1384581) (lf 860280997248581652) (lf 1384581) (lf 1384581)) (node (lf 9224371956933029609626) (lf 945847186716393510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007711)) (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 105015306403890) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1892455) (lf 129757136912476) (lf 1892455) (lf 1892455)) (lf 3522845)) (node (node (lf 10182981046451145187332) (lf 11543511084) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311931) (lf 765693303332175880) (lf 68723839311931) (lf 68723839311931)) (lf 16040943823) (lf 3162451)) (node (node (lf 33537319477269) (lf 136347495694400) (lf 33537319477269) (lf 33537319477269)) (node (lf 63227757748243) (lf 101164465848332) (lf 63227757748243) (lf 63227757748243)) (lf 16712130743) (lf 3408255))) (node (node (node (lf 1409392645) (lf 10201071640) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 945837291984273428) (lf 127004935774343) (lf 127004935774343)) (node (lf 139103053766813) (lf 93463186538538) (lf 139103053766813) (lf 139103053766813)) (lf 2023615)) (node (node (lf 5301723143) (lf 774711499179786280) (lf 5301723143) (lf 5301723143)) (node (lf 16443187379) (lf 120959098355804) (lf 16443187379) (lf 16443187379)) (node (lf 1925227) (lf 12348588092) (lf 1925227) (lf 1925227)) (lf 3457327)) (node (node (lf 5838675991) (lf 1116988373153349678) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 557064) (lf 1564847) (lf 1564847)) (lf 17248952557) (lf 3375457)) (node (node (lf 121506572181645) (lf 16107044960) (lf 121506572181645) (lf 121506572181645)) (node (lf 64327672045651) (lf 7453250299084138692628) (lf 64327672045651) (lf 64327672045651)) (lf 16712130745) (lf 107214866743354))) (node (node (node (lf 13745036271623) (lf 756690503600504860) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 860285396771553322) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1585337444088922204) (lf 1507398) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249050865)) (node (node (lf 1224996691971784716) (lf 92365419708456) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 122609640030276) (lf 135802102669479) (lf 135802102669479)) (node (lf 62129722712109) (lf 111055641034812) (lf 62129722712109) (lf 62129722712109)) (lf 3522875)) (node (node (lf 10330320810210796666888) (lf 1135009369000771642) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027736550504854511682) (lf 115454224400392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16309182643) (lf 3244397)) (node (node (lf 1564833) (lf 1080983764853325914) (lf 1564833) (lf 1564833)) (node (lf 16443416725) (lf 101165002424340) (lf 16443416725) (lf 16443416725)) (lf 16846250203) (lf 702640711002193936))) (node (node (node (lf 11476770955) (lf 837755296893321244) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 1826886) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925351) (lf 13556596804) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 10403094675) (lf 7896026213243641315372) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 1098989372571549770) (lf 12416524441) (lf 12416524441)) (node (lf 9298240007368016167084) (lf 134148204068932) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509)) (node (node (lf 3959644179) (lf 13825065024) (lf 3959644179) (lf 3959644179)) (node (lf 1695823) (lf 765688907030675468) (lf 1695823) (lf 1695823)) (lf 16980582645) (lf 3309941)) (node (node (lf 2214797329) (lf 12819300360) (lf 2214797329) (lf 2214797329)) (node (lf 2039961) (lf 909808495569223700) (lf 2039961) (lf 2039961)) (lf 139105067245789) (lf 954842291477413904)))) (node (node (node (node (lf 1204357) (lf 6862945483724127797272) (lf 1204357) (lf 1204357)) (node (lf 1876101) (lf 14966489108) (lf 1876101) (lf 1876101)) (node (lf 68725987057755) (lf 11409063978) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950)) (node (node (lf 6346382602072256233604) (lf 954848889352650780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 990889780932476978) (lf 1466419) (lf 1466419)) (node (lf 7047274535) (lf 134156257230956) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 117108525670547) (lf 927836087681400876) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738221912093) (lf 81368424022024) (lf 35738221912093) (lf 35738221912093)) (lf 16040714415) (lf 3359063)) (node (node (lf 51129237020685) (lf 1135043453861691456) (lf 51129237020685) (lf 51129237020685)) (node (lf 102158438020455122562727954) (lf 945832893065232396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781943) (lf 878294296783290396))) (node (node (node (lf 1155205) (lf 1080947480969347096) (lf 1155205) (lf 1155205)) (node (lf 819750800968704134) (lf 1098983322371915796) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1135028616763703452) (lf 93465468239914) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105473)) (node (node (lf 11745239183) (lf 783718698434543656) (lf 11745239183) (lf 11745239183)) (node (lf 1515669) (lf 12818350140) (lf 1515669) (lf 1515669)) (node (lf 7181262891) (lf 134152767569980) (lf 7181262891) (lf 7181262891)) (lf 3277107)) (node (node (lf 10268893319) (lf 100062001102902) (lf 10268893319) (lf 10268893319)) (node (lf 1441222253865320480) (lf 14764703752) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7852679219) (lf 3490145)) (node (node (lf 990879889489084556) (lf 138555109113976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 64327135158293) (lf 12349243412) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284664) (lf 117660831105088))) (node (node (node (lf 9740061023700435124228) (lf 9297915703657241051164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 12819251250) (lf 129204361732267) (lf 129204361732267)) (node (lf 1585337444088922144) (lf 1507432) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3187075)) (node (node (lf 10805715085) (lf 11275075624) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 134153237332036) (lf 135801968418967) (lf 135801968418967)) (node (lf 13429734148749317144620) (lf 111055641034820) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 12483035194) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1663051) (lf 1098993765584617480) (lf 1663051) (lf 1663051)) (lf 66528306159701) (lf 3211631)) (node (node (lf 1564827) (lf 9298276037806919712880) (lf 1564827) (lf 1564827)) (node (lf 47834326425623) (lf 81368424349716) (lf 47834326425623) (lf 47834326425623)) (lf 2072701) (lf 92368640737296))) (node (node (node (lf 11476885643) (lf 8855274910680699322396) (lf 11476885643) (lf 11476885643)) (node (lf 11611234445) (lf 14765514844) (lf 11611234445) (lf 11611234445)) (node (lf 1925315) (lf 15838576708) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 12013756563) (lf 837764095133827116) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1099000918718709842) (lf 1531963) (lf 1531963)) (node (lf 1135039063399366828) (lf 1098999263142936668) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227975)) (node (node (lf 12550643867) (lf 786496) (lf 12550643867) (lf 12550643867)) (node (lf 12322920488879339945998) (lf 9395798028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16980549861) (lf 3449251)) (node (node (lf 6509830161) (lf 14965850120) (lf 6509830161) (lf 6509830161)) (node (lf 104576584825608357357961242) (lf 990873288862040084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224653533) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 774702703086764056) (lf 1597575) (lf 1597575)) (node (lf 30239724199943) (lf 105013293056020) (lf 30239724199943) (lf 30239724199943)) (node (lf 68725718605853) (lf 11409358890) (lf 68725718605853) (lf 68725718605853)) (lf 2105567)) (node (node (lf 774704907278172292) (lf 981870487116922908) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550856883) (lf 12819300420) (lf 12550856883) (lf 12550856883)) (node (lf 16577781927) (lf 945853783786160178) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 10268876933) (lf 9150666019036560490540) (lf 10268876933) (lf 10268876933)) (node (lf 11658630518499585654812) (lf 11408850952) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 70926084186217) (lf 3490135)) (node (node (lf 85837127663781805736280084) (lf 14227865684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133605092909203) (lf 1098955282677530636) (lf 133605092909203) (lf 133605092909203)) (lf 70926621122665) (lf 954870334929666092))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 1004400584578973734) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1826911) (lf 11945934898) (lf 1826911) (lf 1826911)) (lf 8658067521)) (node (node (lf 11745222791) (lf 819747495453573160) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 115455096930364) (lf 1499191) (lf 1499191)) (node (lf 15906726059) (lf 120958627840070) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 14429642899) (lf 1080963973644025910) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 945853783786012680) (lf 680003) (lf 680003)) (lf 7718199347) (lf 3195235)) (node (node (lf 270351) (lf 1117005965339394126) (lf 270351) (lf 270351)) (node (lf 64327135043605) (lf 115458653700116) (lf 64327135043605) (lf 64327135043605)) (lf 8255332411) (lf 786467))) (node (node (node (lf 2885787659) (lf 8855211860285916020764) (lf 2885787659) (lf 2885787659)) (node (lf 129204361715851) (lf 1564732) (lf 129204361715851) (lf 129204361715851)) (node (lf 876647) (lf 573500) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 1812111379) (lf 954855486422417448) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 122609640030278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139104396091627) (lf 990907372917112900) (lf 139104396091627) (lf 139104396091627)) (lf 3473729)) (node (node (lf 12416393365) (lf 9298086856935755857978) (lf 12416393365) (lf 12416393365)) (node (lf 12175328513094792527882) (lf 828743704692031500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13724918087124272316500) (lf 3441009)) (node (node (lf 1826967) (lf 14965850175) (lf 1826967) (lf 1826967)) (node (lf 14430134423) (lf 1098959680723976212) (lf 14430134423) (lf 14430134423)) (lf 70926889558077) (lf 7822194185559232315408))) (node (node (node (lf 1155085) (lf 954848888547180572) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 1826920) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852597349) (lf 14764703814) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 1220629) (lf 954857684640202796) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 129749620686943) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584211023) (lf 3162443)) (node (node (lf 12550627467) (lf 1135020364117164096) (lf 12550627467) (lf 12550627467)) (node (lf 1974479) (lf 129751768203276) (lf 1974479) (lf 1974479)) (lf 8121147495) (lf 3219847)) (node (node (lf 10805780625) (lf 134155384815624) (lf 10805780625) (lf 10805780625)) (node (lf 121510733439131) (lf 97867675353126) (lf 121510733439131) (lf 121510733439131)) (lf 1153060609606975708) (lf 954842292282884112))))) (node (node (node (node (node (lf 286725) (lf 702645109048705048) (lf 286725) (lf 286725)) (node (lf 1417385) (lf 76970377863180) (lf 1417385) (lf 1417385)) (node (lf 9224371956933029675210) (lf 134151559610406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056879)) (node (node (lf 86321394720907) (lf 116558702215196) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 105015709941810) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443613413) (lf 14093713490) (lf 16443613413) (lf 16443613413)) (lf 3522841)) (node (node (lf 10182981046451145187346) (lf 113261241024556) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227823600260169882) (lf 76970377445384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175194343) (lf 3359055)) (node (node (lf 15944730714125) (lf 1080981565829988416) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033618231379) (lf 101164465553420) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803) (lf 3539325))) (node (node (node (lf 872488965) (lf 837753097870065688) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 909832138022010900) (lf 127005338443943) (lf 127005338443943)) (node (lf 12839492374438441861204) (lf 945857088226738218) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056383)) (node (node (lf 3154255887) (lf 9298239962830412316700) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 111063493705802) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66528037642281) (lf 8707809056576439468082) (lf 66528037642281) (lf 66528037642281)) (lf 3326251)) (node (node (lf 1677910035) (lf 11677728814) (lf 1677910035) (lf 1677910035)) (node (lf 516143) (lf 11945787400) (lf 516143) (lf 516143)) (lf 1657395039200723048) (lf 3244381)) (node (node (lf 88521223348365) (lf 14630518874) (lf 88521223348365) (lf 88521223348365)) (node (lf 8929206034056095482002) (lf 6567806583544469602324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1693423836756623464) (lf 107214598045750))) (node (node (node (lf 11208351879) (lf 6346436651858344083484) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 122606687420454) (lf 1400875) (lf 1400875)) (node (lf 1827035) (lf 134152364916786) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 9346855575561) (lf 9297996775047603634216) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 12818366532) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772246187) (lf 120952453627964) (lf 15772246187) (lf 15772246187)) (lf 3440955)) (node (node (lf 1253401) (lf 102261024358458) (lf 1253401) (lf 1253401)) (node (lf 1459221259480481796) (lf 4563894280) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880243) (lf 3211625)) (node (node (lf 1319067) (lf 9298239993616737894484) (lf 1319067) (lf 1319067)) (node (lf 121510330785941) (lf 801722102096216084) (lf 121510330785941) (lf 121510330785941)) (lf 16980598971) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422538) (lf 1826884) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1892581) (lf 15838576700) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 5570256915) (lf 783720899605282860) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 134155384815686) (lf 16711622839) (lf 16711622839)) (node (lf 139104396091565) (lf 1062970465587003460) (lf 139104396091565) (lf 139104396091565)) (lf 3195205)) (node (node (lf 1946378251) (lf 1135009369001033786) (lf 1946378251) (lf 1946378251)) (node (lf 1053955576127045770) (lf 9002677717688710758412) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139104664576213) (lf 3178869)) (node (node (lf 2214830097) (lf 778248) (lf 2214830097) (lf 2214830097)) (node (lf 1761433) (lf 81370840334356) (lf 1761433) (lf 1761433)) (lf 114852675792889672658419804) (lf 102264245534736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645111196188696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876137) (lf 765693306889125908) (lf 1876137) (lf 1876137)) (node (lf 9224371956382669815962) (lf 1062940778772856870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 974959)) (node (node (lf 95117487743109) (lf 136349911810076) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 122607492448306) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449944167) (lf 134155183489116) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 86321931657363) (lf 131952938975276) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064438813) (lf 9932275720) (lf 33539064438813) (lf 33539064438813)) (lf 16040943791) (lf 3195219)) (node (node (lf 51129505521685) (lf 138546787385408) (lf 51129505521685) (lf 51129505521685)) (node (lf 102158438020456222141603906) (lf 1098979473544347660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 3441023))) (node (node (node (lf 4630618117) (lf 927825091357048856) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 990896931314827284) (lf 100617059360903) (lf 100617059360903)) (node (lf 139103053717661) (lf 909820588183814186) (lf 139103053717661) (lf 139103053717661)) (lf 1958111)) (node (node (lf 5301985295) (lf 94569274638376) (lf 5301985295) (lf 5301985295)) (node (lf 1466517) (lf 12819300456) (lf 1466517) (lf 1466517)) (node (lf 7449976939) (lf 115461069619260) (lf 7449976939) (lf 7449976939)) (lf 3506479)) (node (node (lf 5838659603) (lf 102266795671606) (lf 5838659603) (lf 5838659603)) (node (lf 1441187619047702560) (lf 573448) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 140753663541484) (lf 3408225)) (node (node (lf 720662262378037388) (lf 16643981408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 51132995624981) (lf 7748398204264028389396) (lf 51132995624981) (lf 51132995624981)) (lf 17249018101) (lf 524323))) (node (node (node (lf 13745036271621) (lf 92369446043676) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 105015709876266) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1585320401457348640) (lf 13557497930) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17249018097)) (node (node (lf 1224996691971784712) (lf 1080956277062369320) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669463) (lf 12818645060) (lf 135802102669463) (lf 135802102669463)) (node (lf 68727060930605) (lf 1098999263142838332) (lf 68727060930605) (lf 68727060930605)) (lf 3178813)) (node (node (lf 1261025489527685140) (lf 113262180548666) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12027664488512300269574) (lf 120952453627912) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9224480056519836713138) (lf 3260781)) (node (node (lf 1826977) (lf 1135026961187078234) (lf 1826977) (lf 1826977)) (node (lf 1098999269653364884) (lf 945857086750343188) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846250171) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 102265050841116) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 13556768842) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990887) (lf 14093533252) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 14161191059) (lf 819749696624312364) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 115455701016658) (lf 16711622825) (lf 16711622825)) (node (lf 1080994218402152620) (lf 1099008059235991620) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342661)) (node (node (lf 6107389979) (lf 14227767360) (lf 6107389979) (lf 6107389979)) (node (lf 61028197556295) (lf 97865930522636) (lf 61028197556295) (lf 61028197556295)) (lf 16712114405) (lf 3342709)) (node (node (lf 4362346521) (lf 14965768200) (lf 4362346521) (lf 4362346521)) (node (lf 136353804877976) (lf 8117513229723985657876) (lf 136353804877976) (lf 136353804877976)) (lf 139105067180253) (lf 79171280175120)))) (node (node (node (node (lf 1597573) (lf 756688304577249304) (lf 1597573) (lf 1597573)) (node (lf 125355869667460) (lf 860285395295158292) (lf 125355869667460) (lf 125355869667460)) (node (lf 53332555816989) (lf 11409080362) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 702640716170477700) (lf 8855392004271011168284) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878437907) (lf 105015306682418) (lf 63225878437907) (lf 63225878437907)) (node (lf 7449927751) (lf 990889780730888242) (lf 7449927751) (lf 7449927751)) (lf 3522847)) (node (node (lf 14295408787) (lf 954857685445673004) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311917) (lf 945837291111350280) (lf 68723839311917) (lf 68723839311917)) (lf 8855513644349823500462) (lf 3408215)) (node (node (lf 51131384569877) (lf 119860592590926) (lf 51131384569877) (lf 51131384569877)) (node (lf 102158438020456222074355730) (lf 990868890010025996) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577650871) (lf 878304193193394216))) (node (node (node (lf 1220741) (lf 1134990677303099416) (lf 1220741) (lf 1220741)) (node (lf 1035927981531660455) (lf 1099000914557960212) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 138553297944732) (lf 1062942977796112426) (lf 138553297944732) (lf 138553297944732)) (lf 8658067577)) (node (node (lf 13892722831) (lf 7600842277067709333544) (lf 13892722831) (lf 13892722831)) (node (lf 2007225) (lf 14965833788) (lf 2007225) (lf 2007225)) (node (lf 16040960235) (lf 115461069619268) (lf 16040960235) (lf 16040960235)) (lf 3309875)) (node (node (lf 12282175639) (lf 1080963973643763766) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 15838576648) (lf 565315) (lf 565315)) (lf 7986896947) (lf 3514795)) (node (node (lf 990878240020267148) (lf 954876377143345230) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 64327672045637) (lf 9932603412) (lf 64327672045637) (lf 64327672045637)) (lf 2056315) (lf 13087014976))) (node (node (node (lf 9740061028098481635332) (lf 94568469331996) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102815948431499) (lf 1564856) (lf 102815948431499) (lf 102815948431499)) (node (lf 843877) (lf 15839199340) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 87970662170764) (lf 131952670539816) (lf 87970662170764) (lf 87970662170764)) (node (lf 135801968320663) (lf 134155384815684) (lf 135801968320663) (lf 135801968320663)) (node (lf 13429788193594314407980) (lf 129749620408388) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375425)) (node (node (lf 10268893333) (lf 131953878499386) (lf 10268893333) (lf 10268893333)) (node (lf 58829174300683) (lf 1099008059235991560) (lf 58829174300683) (lf 58829174300683)) (lf 68727597867093) (lf 3285391)) (node (node (lf 1826971) (lf 122606687084582) (lf 1826971) (lf 1826971)) (node (lf 12618104422856248672278) (lf 990873288056471572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727732084845) (lf 7822176171160722800656))) (node (node (node (lf 13624369291) (lf 9150422815860589019164) (lf 13624369291) (lf 13624369291)) (node (lf 15906218155) (lf 14764728412) (lf 15906218155) (lf 15906218155)) (node (lf 1089999768121016514) (lf 16375513156) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457297)) (node (node (lf 14161240211) (lf 8855274919476792344620) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 120953259155548) (lf 33539064487979) (lf 33539064487979)) (node (lf 1957999) (lf 1099008059235991656) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 14698127515) (lf 16107044928) (lf 14698127515) (lf 14698127515)) (node (lf 16040714443) (lf 9395814412) (lf 16040714443) (lf 16040714443)) (lf 16980549845) (lf 3506553)) (node (node (lf 6510092321) (lf 122609640030216) (lf 6510092321) (lf 6510092321)) (node (lf 104576584825608357357895706) (lf 9003001981259928535060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664527069) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 94568200896536) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 105013293121556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68725987057749) (lf 129753781469226) (lf 68725987057749) (lf 68725987057749)) (lf 2105535)) (node (node (lf 774704907479523460) (lf 1080949679992864796) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 12348809284) (lf 12282388627) (lf 12282388627)) (node (lf 135255904018598) (lf 990889780730953778) (lf 135255904018598) (lf 135255904018598)) (lf 3162411)) (node (node (lf 10537312389) (lf 102266258800686) (lf 10537312389) (lf 10537312389)) (node (lf 11658900734477227884572) (lf 801734195516096520) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 13577380161132323242088) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 131955623329876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8929206034056162730178) (lf 9002956940865608237068) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13872528070710259515496) (lf 963877534184423468))) (node (node (node (lf 4764803079) (lf 9298113859841822457880) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 122606687125542) (lf 1384489) (lf 1384489)) (node (lf 794719) (lf 11945951282) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 13892706439) (lf 837761893963087912) (lf 13892706439) (lf 13892706439)) (node (lf 11437260579116744491030) (lf 122609640030268) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16040943819) (lf 1098993770148298834) (lf 16040943819) (lf 16040943819)) (lf 3506487)) (node (node (lf 12282159239) (lf 1116992771199860790) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 1062947375842476040) (lf 1663171) (lf 1663171)) (lf 16577896691) (lf 3260771)) (node (node (lf 221207) (lf 981901273442500692) (lf 221207) (lf 221207)) (node (lf 14832804051) (lf 120956211920916) (lf 14832804051) (lf 14832804051)) (lf 8255135803) (lf 1597536))) (node (node (node (lf 5033271307) (lf 9150359765465805717532) (lf 5033271307) (lf 5033271307)) (node (lf 837765199746654346) (lf 778300) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 942183) (lf 13556596796) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 3422724115) (lf 9298113868637915480104) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 120952655151174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132507057873069) (lf 115455700910148) (lf 132507057873069) (lf 132507057873069)) (lf 3506497)) (node (node (lf 12416458905) (lf 8043735281518988918842) (lf 12416458905) (lf 12416458905)) (node (lf 12175328519691862294538) (lf 666609715228344332) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13724936101522781798484) (lf 3457393)) (node (node (lf 1564815) (lf 105013292728328) (lf 1564815) (lf 1564815)) (node (lf 16577650839) (lf 81368558632980) (lf 16577650839) (lf 16577650839)) (lf 68727329366109) (lf 774698307187736592))) (node (node (node (lf 24740957921293) (lf 85768349941788) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 15838576735) (lf 1433647) (lf 1433647)) (node (lf 7047258181) (lf 16375513158) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 46731190509587) (lf 94564442964012) (lf 46731190509587) (lf 46731190509587)) (node (lf 855786745484361882) (lf 134153237332072) (lf 855786745484361882) (lf 855786745484361882)) (lf 7584210991) (lf 3195211)) (node (node (lf 14698111115) (lf 116554675683392) (lf 14698111115) (lf 14698111115)) (node (lf 1695889) (lf 134149814779916) (lf 1695889) (lf 1695889)) (lf 8121147479) (lf 3375485)) (node (node (lf 88521156264080) (lf 1004393985764278284) (lf 88521156264080) (lf 88521156264080)) (node (lf 138003542139083) (lf 12349390886) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606910172) (lf 1080943082923098128))))) (node (node (node (node (node (lf 90119) (lf 85772107743256) (lf 90119) (lf 90119)) (node (lf 11611218053) (lf 76972189843468) (lf 11611218053) (lf 11611218053)) (node (lf 8191345281055680184474) (lf 101166210318374) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056863)) (node (node (lf 95117487743115) (lf 119857237147676) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 105015306387506) (lf 131403384971431) (lf 131403384971431)) (node (lf 1941733) (lf 134154512400466) (lf 1941733) (lf 1941733)) (lf 3391773)) (node (node (lf 10182981044251920580612) (lf 116559775957036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222026797) (lf 1062926485121237000) (lf 35738222026797) (lf 35738222026797)) (lf 16175194319) (lf 3457359)) (node (node (lf 51129237069845) (lf 1135024762163740736) (lf 51129237069845) (lf 51129237069845)) (node (lf 63227757764691) (lf 945857086213472268) (lf 63227757764691) (lf 63227757764691)) (lf 16712130791) (lf 3359103))) (node (node (node (lf 1409359877) (lf 102264782405656) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 909808494965243924) (lf 100616656707719) (lf 100616656707719)) (node (lf 139103053766869) (lf 1098979475557613610) (lf 139103053766869) (lf 139103053766869)) (lf 2023663)) (node (node (lf 5301739535) (lf 9298275991627431346204) (lf 5301739535) (lf 5301739535)) (node (lf 1515699) (lf 115461540216914) (lf 1515699) (lf 1515699)) (node (lf 13282160193960349040680) (lf 8707854092572713254962) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391789)) (node (node (lf 1677910023) (lf 131953073193006) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 1507336) (lf 1564859) (lf 1564859)) (lf 1657395039200706664) (lf 3277149)) (node (node (lf 121506840682645) (lf 136354072559706) (lf 121506840682645) (lf 121506840682645)) (node (lf 1744981) (lf 765693305077186580) (lf 1744981) (lf 1744981)) (lf 1693423836756607080) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 6715371533333206204444) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 1062972118746890278) (lf 32438747504683) (lf 32438747504683)) (node (lf 1827031) (lf 1507388) (lf 1827031) (lf 1827031)) (lf 8657838145)) (node (node (lf 18143082815497) (lf 11274813480) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 14965850180) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224444023324234301610) (lf 6979878972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473723)) (node (node (lf 13745439023113) (lf 1080966172667019322) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940565910645915652) (lf 129749620326408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315731) (lf 3309929)) (node (node (lf 1319063) (lf 9298276022413756923988) (lf 1319063) (lf 1319063)) (node (lf 16443482325) (lf 801722104512135188) (lf 16443482325) (lf 16443482325)) (lf 16846315739) (lf 684626314640162832))) (node (node (node (lf 9597722763) (lf 819740900531290140) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 1564742) (lf 1417261) (lf 1417261)) (node (lf 1925349) (lf 16375513148) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 5570453523) (lf 819749694476828716) (lf 5570453523) (lf 5570453523)) (node (lf 101717107875993) (lf 111057654505546) (lf 101717107875993) (lf 101717107875993)) (node (lf 139104127590573) (lf 1098999263142838340) (lf 139104127590573) (lf 139104127590573)) (lf 3227973)) (node (node (lf 3959660571) (lf 9298239979323086733370) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 91268860657676) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980549875) (lf 3228021)) (node (node (lf 4362346525) (lf 1826824) (lf 4362346525) (lf 4362346525)) (node (lf 2040021) (lf 1062930883168206868) (lf 2040021) (lf 2040021)) (lf 114852675792889672121417788) (lf 9297996761853464100880)))) (node (node (node (node (lf 1106053) (lf 8855139800492854706200) (lf 1106053) (lf 1106053)) (node (lf 1417349) (lf 12819005460) (lf 1417349) (lf 1417349)) (node (lf 1810525) (lf 12349423658) (lf 1810525) (lf 1810525)) (lf 909407)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 909832140035276850) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986815079) (lf 15838576744) (lf 7986815079) (lf 7986815079)) (lf 3408159)) (node (node (lf 10268876947) (lf 136350985551916) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860077) (lf 801722100888010760) (lf 68723570860077) (lf 68723570860077)) (lf 16040911055) (lf 3277139)) (node (node (lf 33537319477261) (lf 1117024657037197376) (lf 33537319477261) (lf 33537319477261)) (node (lf 102157552558725185994768402) (lf 76970512121868) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880247) (lf 3506559))) (node (node (node (lf 4630683653) (lf 954846689523925016) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 81370840555540) (lf 127005875364007) (lf 127005875364007)) (node (lf 138553297944788) (lf 945849385739649066) (lf 138553297944788) (lf 138553297944788)) (lf 1958079)) (node (node (lf 9731956875) (lf 774711501327269928) (lf 9731956875) (lf 9731956875)) (node (lf 2007219) (lf 134153237889140) (lf 2007219) (lf 2007219)) (node (lf 7315742795) (lf 120958627840060) (lf 7315742795) (lf 7315742795)) (lf 3162419)) (node (node (lf 5838921751) (lf 9297996782744185028662) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 13556596744) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1990771) (lf 3440993)) (node (node (lf 8117288054694580748428) (lf 16912449632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 64327135158341) (lf 765693307493105684) (lf 64327135158341) (lf 64327135158341)) (lf 16712114361) (lf 548928))) (node (node (node (lf 22541666230281) (lf 7822176177757792567324) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082665643) (lf 105014769516586) (lf 102816082665643) (lf 102816082665643)) (node (lf 12987084341976450695200) (lf 14094368850) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304157634800)) (node (node (lf 1224996691971768328) (lf 1134999473396121640) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 129749620613188) (lf 100617327796375) (lf 100617327796375)) (node (lf 13429788193594314408036) (lf 134148204068924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277117)) (node (node (lf 1261021641035644936) (lf 116560715481146) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12027736546106338197510) (lf 129749620391944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007157) (lf 3309933)) (node (node (lf 1269911) (lf 1117024657037197408) (lf 1269911) (lf 1269911)) (node (lf 1761367) (lf 990893083024130068) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 7822122127965194256400))) (node (node (node (lf 11476787339) (lf 7822257242551085383708) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 14093639762) (lf 59927477723149) (lf 59927477723149)) (node (lf 1892547) (lf 14764703812) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 1062964968028889170) (lf 16711622809) (lf 16711622809)) (node (lf 1135039063399415980) (lf 9003002015344788996178) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162439)) (node (node (lf 10537361555) (lf 14362001472) (lf 10537361555) (lf 10537361555)) (node (lf 43435743043599) (lf 12349177868) (lf 43435743043599) (lf 43435743043599)) (lf 16712114389) (lf 3252619)) (node (node (lf 6509830169) (lf 12818350088) (lf 6509830169) (lf 6509830169)) (node (lf 1794139) (lf 945837292588253204) (lf 1794139) (lf 1794139)) (lf 141304224719085) (lf 1080943082922835984)))) (node (node (node (node (lf 1138823) (lf 92369177608216) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 105015709696020) (lf 1368103) (lf 1368103)) (node (lf 68725718605909) (lf 115460130095146) (lf 68725718605909) (lf 68725718605909)) (lf 2105591)) (node (node (lf 774698310208405636) (lf 9150539909450900865052) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289920813158002606098) (lf 1098983324385181746) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6912794663) (lf 97863514685490) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 86321931657349) (lf 1116987273641721900) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723839311901) (lf 1062930883167813640) (lf 68723839311901) (lf 68723839311901)) (lf 1974385) (lf 3424599)) (node (node (lf 51131384569869) (lf 13825212494) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410819158163) (lf 76972793823244) (lf 120410819158163) (lf 120410819158163)) (lf 9150697582724241866934) (lf 107213658521640))) (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 1004396186532397094) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1135028616763703452) (lf 12349489202) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067569)) (node (node (lf 11745222795) (lf 783718700582027304) (lf 11745222795) (lf 11745222795)) (node (lf 2007189) (lf 14965850172) (lf 2007189) (lf 2007189)) (node (lf 16846266603) (lf 120958627840068) (lf 16846266603) (lf 16846266603)) (lf 3326259)) (node (node (lf 14429659287) (lf 1135007169977516086) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 16375513096) (lf 581699) (lf 581699)) (lf 8255332435) (lf 3539297)) (node (node (lf 990879889489035404) (lf 963883576398102606) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 51132995510293) (lf 9932668948) (lf 51132995510293) (lf 51132995510293)) (lf 8389615707) (lf 131954482479168))) (node (node (node (lf 1138699) (lf 7822194192156302082076) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 1827000) (lf 102816082649227) (lf 102816082649227)) (node (lf 876645) (lf 16376070260) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 111057050353734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13429788191944845590572) (lf 111057654333508) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (node (lf 12175328519692063694914) (lf 81373255860236) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 66528306045013) (lf 3375473)) (node (node (lf 1237135) (lf 1826879) (lf 1237135) (lf 1237135)) (node (lf 12618104422856248573974) (lf 81370840268820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727732084797) (lf 6420241635954756255760))) (node (node (node (lf 13624500363) (lf 9297996768450533867548) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 14967079004) (lf 130303739125901) (lf 130303739125901)) (node (lf 1876069) (lf 13556596806) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 14161436819) (lf 9150422824656682041388) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232307) (lf 1062970465587028060) (lf 67624059232307) (lf 67624059232307)) (lf 7584211051) (lf 3293511)) (node (node (lf 12550627475) (lf 16643981376) (lf 12550627475) (lf 12550627475)) (node (lf 13893197967) (lf 120955675049996) (lf 13893197967) (lf 13893197967)) (lf 9298276040563618513108) (lf 3539321)) (node (node (lf 10805813401) (lf 6980100104) (lf 10805813401) (lf 10805813401)) (node (lf 121510733439179) (lf 1098959680724336660) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345131228) (lf 9664462864)))) (node (node (node (node (lf 1597579) (lf 774702705234247704) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 122605479165972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53332555767837) (lf 134151828045866) (lf 53332555767837) (lf 53332555767837)) (lf 2056439)) (node (node (lf 1171471) (lf 1116978477548699676) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 14966784068) (lf 16308953267) (lf 16308953267)) (node (lf 66528037642343) (lf 97863514751026) (lf 66528037642343) (lf 66528037642343)) (lf 3244331)) (node (node (lf 117108525670533) (lf 11677466670) (lf 117108525670533) (lf 117108525670533)) (node (lf 532543) (lf 93463052107784) (lf 532543) (lf 532543)) (lf 13577380161132323242088) (lf 3391835)) (node (node (lf 86322065875085) (lf 138552693194836) (lf 86322065875085) (lf 86322065875085)) (node (lf 8043744303020015894674) (lf 1062926485121990668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515496) (lf 981891932693938220))) (node (node (node (lf 2617368583) (lf 1080947480969609240) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 1004413778718703654) (lf 57727112241161) (lf 57727112241161)) (node (lf 778331) (lf 115460666966066) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 13892968591) (lf 102265856147496) (lf 13892968591) (lf 13892968591)) (node (lf 11437512784544503578646) (lf 120952655151164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040943787) (lf 120958627938396) (lf 16040943787) (lf 16040943787)) (lf 3522871)) (node (node (lf 14429642887) (lf 12482773050) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1098976173398310920) (lf 1728707) (lf 1728707)) (lf 16846332147) (lf 3309923)) (node (node (lf 221199) (lf 1080980466318442580) (lf 221199) (lf 221199)) (node (lf 16443416787) (lf 9932963860) (lf 16443416787) (lf 16443416787)) (lf 16980599027) (lf 116561319559252))) (node (node (node (lf 2885804043) (lf 95667980976156) (lf 2885804043) (lf 2885804043)) (node (lf 1053944579064430763) (lf 557119) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 942187) (lf 14093533244) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 5570207763) (lf 1080956277062631464) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 6980100166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139104127639725) (lf 1062964968028782660) (lf 139104127639725) (lf 139104127639725)) (lf 3522881)) (node (node (lf 828750302635278484) (lf 954865382027067450) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 129207314800843) (lf 7453151215494289850380) (lf 129207314800843) (lf 129207314800843)) (lf 13724936103172250566740) (lf 3482023)) (node (node (lf 8191210140627507527822) (lf 81370235961352) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1108007568553951382) (lf 909808493555908628) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366077) (lf 9297933711458680799248))) (node (node (node (lf 9887580933094851559428) (lf 1080949679992602652) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049777679) (lf 16376127604) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852630117) (lf 13556842570) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 46731190542357) (lf 1080958476085624876) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 9395339272) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7449731119) (lf 3244363)) (node (node (lf 14698373275) (lf 1080980466318344256) (lf 14698373275) (lf 14698373275)) (node (lf 1974417) (lf 828760197366693900) (lf 1974417) (lf 1974417)) (lf 8121147447) (lf 3391869)) (node (node (lf 319523) (lf 9396019212) (lf 319523) (lf 319523)) (node (lf 121510733373595) (lf 11140562982) (lf 121510733373595) (lf 121510733373595)) (lf 1139548161054703836) (lf 1116971880478933008))))))
set_option maxRecDepth 524288 in
private def p21976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c28044638e7a118a39dc73b08c51ce639c84628d2b1d0423146938e7e118a0e1c69303851a4634a81c28d1b1a440e146618d1a070a006c6610019197632e800c8cb3196400646558caa0032328c65100190be619082f885f70c8417d43f3887e0fca1eac44107a90f5e22083d686b30ce41ac435d86720d721abc33906ad0e4e19d83929bf710f4227444b887a112a226c43d089937460fa8dd09b7b0c9c6de4d27888a349a6cec3271b3936b619f8dac9bf307cc2284d4d8c8e35326c3c4b31b0d359619e8d649acf0cf46b34d738a9635ca6a8c33d1aa134b619a8d2c9ab30cf46ac4d45866e3512690c3271a41341e2158d06851b0cac146437988920de2202c44508090da619e836886c70cf41b14361867a0d8216cc32905b10b7619482dc85bf0ca416f439d867e0e72182c32706090bfe19382fe85fb0c9c17e43a5867e0e921cfc33f073d0f7e22383de85af0ca416b42db86520b6a1b2c33d06c90d9e19e836687470cfc1d1440d888a1032204c4450811101e2228406881711142054841890e21026d4c33f1b5134ce1948d329bef05346fac72f0d031dcc3404df387f6077a347c68f038537c601783469bdf04246f6cd83068d1c6e39a871a8d771dcc35d4deb808a077a6f4c5090a59379e0278b269bcb05cc0d64de38ab637861a38ddf8dd61daa6eec0dd11c1376e33e876a9bb3126c2d94dd789b6138423a42898c620a240ef4dd58b8a16fc1524dd3817602dc0104347866a0d1a6e8c43d0c8e113a6e7cbbd18c206445bb43a1867e0e826e6c3131b97107c6e14dc988ca085266dc3b319b533761dd83b319b9371e31f84411b820e1438e871f0f121e043958715089e06e41ea4dc58c7e107c6db81e90e6e066c345c6e10d15370e0fa88f69b8305b42de838507e536fe0fd815e9b7b171417f4453887a114a6ddc5050a0611d26dcc72f0ee31dcc3b84db7887a07a420f844e99df1abc3714ce797ea339c1d88cee91c30cd401781071b060d1a1d0c54b07412176470888110ea0c1c42e4db582e202240d64af38c9613942fc4a35946a2bcc1d88ad49b4331d45e183b1190d0e8607b83a091ef10f4323844f1a9e0cc2470cda112020c2447b4841806609e410a47ff9082238402787fe803711bc00d823886030c9c1804db3838a073c0af46a58da61a926d8c1cd03b6057a6d7cda303ee073c0d84dad81da0e8a6d5c44707d936a622284470739369e24d84990c61369612782fe852f080c14b4da383ee057a6d0c30d062625226cfc33f01da0e826cec5c50601255e4bb888d0612255a6a4c64b1a91366e19f83a08eaf121c10a84df08e919a63a387290cd11aa63ab86a89b3302941414303864e0c0a6cbc3270b8a0c0a6cac17303652dee262807704c50a46195829096d32da45b8826b16f5364e23e84a89b230a346c7c5110a1a11d21a1c33506853636100805b0499362e23e83469b1300b41a44d8784020194126434989020d22375c7290dd519f6394867c9b0b0cd40c98d2d1a8e360e376867f8da619fa6c0c46b08da17426bfc46708d217426bec4fd064a029414047598efe1e043ac432f8c760cba228c43d0c8611426bdc33509020d126bcc47f0bbe135a6bbc6af0cf1092e032824a8d5f1de43574d75921613344d74d7381ee0e9215fc323057d35c6014834500a235be33286e49a9b0c7c6a64d6d80520d126b5c2731ad300cc10a4d6780da0d8a6b2c17502e20d8a6b1c44709e600840b781de9ac31b546afc7890d51066621e84510332357639686878f021a1a6adc5c10b7e11d204ec4bd0a29026604c80110139356603683649aaf170c21585fc9aab13f42924d5389fa08641414d5180da0d9a6a7c6dd0e671cd43994d4d83ea0cca6a5c0310e8600826a4c5030c6106de22283270b9e18c20dac1b5038a06da69ec4631a7a135a6a3c3bb01ba04226a2c49700860d42332c77b0cc910de1f785d3086d350e2e286309a83192c2fb4d3f8ca61b8a69ec7490ef21ce269dc4af09a534e61a28d3789ae34d6373874b8ede1d2a698c5df0ab91a76698869c8cb7196c3b4855c9a6716540a082da8df71bec698c7790dc534be0c980829a5b120c01783bb069134ae1d980df021134a60f481c3089e1a343c4872a8cf71d5433d47758d061cd43ba4d278b861022049c06b0125348e19e8d2289b30b24023823889ab136422b84d49a4b12bc26b4d23898a01dc1b24bdb97b60ad45e44d1f9a3e2dca690c5cd05fd347623a85150a7e18c2002c005000634723a1c0eb01d2077a34bc7430d2d347e13c8c72851f0cac14746018892144c1bc45ff8bfe18543004d1d8a660a5a68dc13505c6057a68cc69b0def1ca437b47018e021a723abc7890ead1bbe3bc86fa8ca7194c37747438ef21d0a68bc7790d391bf637886fc826f04dc0ef470f8cb61c3a3a2c491069d195e32b87448d67196c35946f18cae1bc2380c7790e911a663bd869885170cac145465f8cbe1c0268ac7790d2d344e358869f8ede1a7a688c4930951343e0678d0d8e6219d63af867489e704ec09f802089df13cc23384ee9a1704f409c80209a1304cc09880209a0f170c0ba84089a0b1b043c4877c86630c7c1984d03838e073c0d94d018c3a186c0d081a703bd33fe0e481d1036533f630e861502e60c0267dc61d0c3633e6022804703bd33de137826b16d1) (ReplayFast.packedGroup 6 0x2ab431281d315162a1452582b3056a080450a8a9707760d1c3718653069e0d441b583cf06ca2a3c25980650e7219441c58a911db7366c1d283bd081537266e48ed9848229526e4c329065608cc00783290656372411a4afd8dda0d12566c46b09e12ab676c8acd09062bf415a8aad1db311f4530471988d613a2383c7070e313b5e07386509dab12142bb847109d11dd60958e7f0d531dd40a645498a921aa43a24ed389723562768c4850bea15da767c3f7073937761dd8ddc9d9b00f402a4ecb9caa3a9a763c6f71d8e0d92764c32706520cac75cc233046a006475c4ec786d60d3a762c6e306893b0e37583449d8310bc1fb83de9d7f05142cc83ec9d7b131403b82649d7712c439c4eb988da0a9275bc6f10ca93ad600b80949d6712441a54eb187ee3542757c05d01053ab62a085769d5712e42744ea98002000c1268d1305313a7e193832b1d3d3a9e02d80829d4b12043bf4ea385ea12c46c64ea185ea0a6274fc06b04b93a76248803d06a13a6e29d80e70721152627e852286430c842dc873c87370e6c1ef45458a92151274cc5b90bcd09460108dd304a138e60568e389d2f185c313852c9d2b15f409583d69d2702bc058802099f7186467d82909c8b07cc7224e918b0604bc1604e8f825615f41ea468b86221a2a746c72f0e621dc43ae85a50c1a1472745c0f100413a262298e830d7e1cda743cd0b00420a7416d4d4b80d6352a742c06b01353a0e094857f058135d66ba89aa9b8f12946e34e8182820f7a0a8c1ef02a139fe2be85a091d704a409588ea9cfb05bc0d640f181ea03c40ef4e7b907610844034d95836636540b882629cf3003c00b809a9cef0c9c0b981de9ceb05cc1814e0f860e091c7074e7380d612ec13043f58b7a0fd2738c1731b3939be3c78e6d9a1a032a714c1f31c52033269cc43d025634e4229421f8076087a72fc5131cbd39ae1c08b7b9b4a02fc2898b7b06f139a62db85e69ccf26b4210888c9ccb1c1c39846138d7e184a731c3a50799362e31c8d8a9cc3374c1484e5f817e0a4272ec1730361396e30b86191cb51a2e0b385b90d160672128c251051d396e110829103ae0b7217cc16b05f139661278da5817e369272bc0811cab19cc3764e53849a00ec32e86a29ca3195c3724e4f842e090a6c2cd851bf5393634086d90665392e07f8bb49c9305fc1804e4783ee06ca722c0a7019538463108e108e271c4c39584529ac7022c6b146d782ce1b5a721c16f02e2008236bc3110dad39060b98d969c6b13f4052872b0e62357c33a875d1afa38d40654e3f89ae38f633987509c7716343184e3989fe0dca2a2c5450c6138de27f82809c6b09b42914e33862e0c7a718c7310eba19d43958d5f014a13f46aa8745047e0332717c1670daf16e417d463b8976097a09bc447026d0cc631d83310bce1da436b4e2d822e043401047858c8a1e12715c28b052214341314e299a1a114a713c1fb1c3238960eb815e9c47342c16e4e218b9e103270fc4e308e9387604680870041386e2c1812f07ad38660fd80d49c2f04d416d4e0389f6380a70ac0310129384e0598e11849e0a3a3c2ce090ec6148a345c5e70d161e12707c16d0b7a0bea1fac16d07e938360ba840a9ba313ec1b946059ba2148a293c17f0b9e102a290c5270c0a1482704c1e71c1138167028e0b8dba1ccc2294e098c8a0cc2703c0b3051d381632383309c07029c1b94e018eba14926ffc06d013537f62e1840a8ec71b7c3b14dd18ec2114a341c6830db9371e27d85248ec31ccc3b04dc18a120a3a6d2c513051d366627f82828e1f1c3c3744d918e2e0f526c5cdfb0bce36163b4872c9ae337e468680cc9adb1b743998dd09a931bac3494d478d4a1a5269cc6610e55343e6878df88e83070c3a04d298906378a3c8c0a701991e3e31c84211bf51e361d78bb68f17142414647898d961cda3c3c68102a10a2619582888f0310f4694477f866a34e23bdc57d1b8d1de61958d90833307a40cc4773866a35c2227c63f089d1dbe21f8dc08ebf00a46c545c18b8235223a2c3251b310cbe1958da4863f0c7c1974349866a0d2239ac3351ad91ca60178d84849712cc1254709866e1d12370c02f1a8d0cce18f833285030c94140424984020922126c20104990d2e19b834a86a30cdc1a842c186460b0210fc1ff043d08760ff821c85070c94141435b86720d6a161c32305850af619182bc8533080c14c432d863e0cb21a2c33506890d0619a834087230cec1c8434d866e0d321a7c337069d0e3619d838c872b0cec1ca438f86760e3a1fac43f07e90dce22183728d231b8434846df8dc21b7a365c6e10d951afe37086be8d0b1b8434246778dc219da0e1c73503851a2639a86888da71cd438446838e6a1a0a006c6d300191b4636986d08ce71b4c339466b8da619aa35bc6d30d6d1976394865c8ce31ca433847118e521c423aec75f0eb91c1e3af87068d571d7c35547178ee61c5a3b4c7810efd1c7e3c0871e8d871e0436146a78f021a9a39ec7890e7919863c486608e3b1e2438e47138f121c4a382c7890e091b063c486c08d731e2435c47558eaa1da2393c7550e4d1b3e3aa86ce8e4b1dbc39246ff8ede1bfa337c76f0cdd14063bd85008e731de439c46518ef21942385c7790e15184e3c886128ea71e2c30947418f1e184a39fc78d0c251cf63c386128a03)) (q (ReplayFast.packedGroup 6 0x61e1d380fb030d1af60c683a71db20ad4554418d87620ecc56a82b5153d061e30d84470c5236c42d983ec807f1b846f188e10aba0a5c0c3818d007e10844e445d78b3236aa22ac3b1068d0aae1558ac6858308e417182e507d90aae2488a1305560e9c1dd83b115ca3b6456d42ab9426115455184910926175c57285af091e11744f982c105562a32160c02f068e1b8c38586af088e03744708297028a051c16083ed0d7a0efc38d8adb07ae0e422ebca13005e12442498aa3091e123422a845d1bc6166c01783470dd21d542ae8de313b610ec2eb873f0d762adc1538a8c956f00bc1a386e30d5e037414b8e8311c1175e2eb8ab69df71b9c3a584ce954712445514ef988e211a42784ef780d6098277ac66b0df12b4e1d48ad29a1f07cc6874ebb840211e475d4a1394263bce1598a569de30efc76c4eef81ce14ec34a495d87e22572728c3c31db1364e7288d929ddb039c14c4eeb892600ec11f821c9d8b12ec1314d6d83ea191c6b683329c53029c7144ac789222b1a72ac6ef1d89363622284191b192bf601680830ce62bf2717c7610a45363620f89a48e473a9c72a83488087010c24b834e8d9714c46ed8d2a87a307bc31f8dfb1b7216920b4c4451a5615740c183d0807f14cc33f8483066a1b8406e855d0ab6078c0b48d8d05320a5c20d83f3062204a439087230d761b2c3488e83007e38ba4e4c4470876111422489c9137204bc74780a90e2e1a3232dc65b0dd12b362328acc9dd3120c4704ec9839a07542228ec887a711142174369888a112403b84c506d10f462e9843481570f4c1e8836f06da1d02054c0a901561942083c1071bb7376c2ae4ee7824206c2772c2db05ba0a7c11484749dc715ac1f64e37815a38da770cedd1bf5380670083329dbf190c6fc8edd8ec2149232cc66f0cb13b6e01d87729c03380436d4ed98a8236a2764c1ad08613b1e076839e950f14cc06e83470dc61bb437486af0cfe2a1a754c33f1ae53a8622284491d0312e41b04dc98b9e05fc1814825862e0c444124a038902280a6c6c5390b720a62227c43d083a15542278db90b41350e3258d429aef0b9c16e4d319aee0a6257cce51094d1a9607886a495e3010c10e4aeb832234aa571c5c308092b4e1f88998959312ec2764ac589720d92560c4c506cd2ace02e8080955f05740ab81de955b10bc0ba8438955710bc21c8aa782ea1032552c61305812a86248803d069d27e64fc81910ed619f46954a9b896209b46c6421f8926087a54cc49109511a6634c8654952f15cc2fc4a918b2a3a0212ac25502f60bf2547c01d01352a2e1fb8dac950f1d5414c86e106221572528c01d012d293e073853b072529360048298949712c426b4a398dbe1dda34ac2990d6e1a52519c2990d9b1abc366477f890200bc3bf4a2d8b421ddc36f8332944b1904199403f83fe017c01f800c925b119c238857690cb2194498830912592876328867894371bac6964a17854e295250ac017012d2826009801d0129280e1a38d3509a527e61d985311a6127be17a8ea88dfb124425346a38dfa0d6a338cea30d4619c475349eb8a82366a4eecd6f068d1bd601483471ade014a1a8ca391db20d42352c3bf1b350d466e48a79155a0ca41958233046a3b2401b8017003211ac236848b06a227bc4f589e905660ad44ee89f9005e03741dd8a1b071705144704351864e0cac194823508d608cc00b8265091600dc7648dc904ce2ab41a88ac515362a1c527833705660ad41018a1d15a62acc06e853305ea2a1414c8ac91d8e1ad21a8c32706560ca411a846b0466005c132848b08da006401b8ec91b92099c53c8aad00520e2c37a8a4b1436289422f853b14122a845268a17154e2a6417a83510df2194c35286e31b1a361c1a38a03154a0edc50a8d5094130c9c1958329046a11ac119801704ca122c2368019006e0ad45198ae314a22b0457882f506a21be432986a50dc636346c3834714122bac1db8d5107ee2be21a8c62503a60d3c1a8836b079e0d9476d4a2584060cd4193832b065208d42358233002e09942458037144a0d1c37186530d5e1ce451682b51466294456080dd1d4128b6193832b04ca2a84526834f09660dac1b28aa4944b080c19a832706560ca411a846b0466005c132848b08da006401b83a7144a2a845268a17076e0ec45558aa71b360e8c1fb83cf154a0d442598a298dee1a4a512c3a704060cd4193832b065208d42358233002e0994245846d00320ad45198a5115820edc1d882f515f22bc454283a307ee2baa50dc2671496080c19a832706560994194853315160bc42cc8de3074e0eec1da83af143628b451483a307ee289450582f515092a2e2a782b89497080c19a83270656099415982b7154229345578a990a660bd45428aa506ca0d9c1b587090df2194c35b86e305320d1c07383b5154e28561fb8aaa8deb099c52a814506560ca411a82330032005c01b82b3056a1bd45108ddd15c51bd61018029066a0c9c235832b04ca122c50a8a0b143628cc17a85331496039c5148a85144a0d941b383f706d628b438483b50bc2196c37a4a858966351c6c34a4b864e0cac1328a0b04060a6435a86f70cba0d3c032836b06ca289250ac14508da037447083a707620eec57883e51b350e2e0148335064e0cac194823508d608cc00b8265091611b400c80371d92) (q (ReplayFast.packedGroup 6 0x12fc1324f5d83f2023c06a4e33838e38ca7adc0b1027a01227acc0ff12fd3d5e4c8887f0622251a7aac56715e53cce41881e310f93a2e317862d0c4e01241ef833f1d1511ce09981571e6511be23784729b2318bc310862d0c3236427a9c4bd06c93cce7a68f329ea318bc3168f4f80d2019c0ef460380d2180a79dc4bf04c136466d3823a8d13342479d802086d315fc097820b0f6202cc2868e191a5e18846c786890ace026c1b48069081e10c4778840d0e5e0e0c6c84f4d8932090a7a5c11905d636ba7a4c19f01353d1e018809b1d3300740914995878e0ef44ca4d059a0a3a62715c017017638aa7a2c5090bad024e01980929b530a8c6d44f438ace15326e2c0ff1b893d0609a82e71c2e0ab40af4f3f8236026a79ec5f509e13cee087815e9e730e642a64f379b9210c2344c2eb02320b0218fc46d08e214520cdc0ff03da0c5c211831f0db21b74340868903351aa6094857f0d513c0e2ba8f028d9b1b3418e4f358c4218642fd4e4985463922796c1731e590b6616d82d9027a08da039c2ff00e60c02777c17b04c11a36777868c9b6f18fc6db4f338476090a239c4730a292b961018ae49e5b188473a8f2d03593cc60f7844e9e5f12d42754f278aea3c9a796c4bf1ded36e66dc85a29e4f188430c8f268337066c0a64f2b8e3e1d4a794c62f0c5a068408e8e9303bd3c9e2fc85d7896a13b2287c50f0bad37d61518300803f107c07f844d1bea052a00ac015003e026a744c2e104423a22792c0310245014e014805285d3088417482429e47188430c85f89d130a7c16c4df7867e152c23a4db79c9e3a223d1c7a308e9180e0d1809a8b7b0a7c16d45a783de03fc6fb8db682db16f40b683f28b47169c30185a29e4303040ef4f1f883a244278ec38308193c6e03782609e3310340e783de9e1f07bc0948f0e9b0b361474c4f17877a103278ac31710b13c4e2158e0c8cb3196404146a98d521682788c63f08a53c3e6fb844c9e1b050416f4f0b881a3c261de84389deb04bc1ea428b851638aa029c03d1d3a3bd402946138646160c3098e909e0f1084782c3171b853c0e21685fa9e030a6c6ce466582520afa32ac6650ca93bfe31f8e8983de3a2277ec64308a53bc6321844a92671d0c0a1451d931614744994af182fe05dc1d14a9782820b720dec6210c3217f20dcc49715e1054e3108619152d053e0a981b9029d066e0de819a9ddf1aec15f4eeb80da025a76cc4cd12f13afe26688d8851702dc145469789263bac34b84a69c0b237c70288cc9d472f9439f8bf69d4315fc09487409d1f18fc0f784529d0707b4702428b80d60a2a739cdf708a539b60fa8e049c67075c06a4e058c8e3812334c66900a51e060b387809c4f00f46f14e098a260e022c6c2210b1937c62bf85a49bc700a40298d6f9ade1cd26d8cdb908a536a60b983008a3b18f42bf851d0b4a1dc43ad4d8981660a2a6bbc06b012d35ce48888ef061623e250eca1d0211354e0e281d101a9350e1818e7502f6026a69cc1f9035934be1ba8d589a4b14cc06e829895f32be41a24aeb88ce11945754d07854e0c0267dc1f901a92fce06e818c95d70a1c11b801704c101ce039826095cb0cec77746cb87661b2a352cef10d492a1619c8a848ce309bc3384adb83de34e2196c1f1065911560178454889f18d422749f988fe27e22a4c4fd0a912b1e24083408ab707cc2ad4aa388fa37c2546c3271a85295e0158aea949300b41a34a4789023492522c26b1d45290e05d8cfa91ef07cc47b4a41864a354a41bc13d106d28fe1898e08843f08fc10f458d826a35da1cdc58d073528f60f38e328f1f07a43c74a3b866a36223afc3350ebd092e100824a946f09dc7394a35888a341a01fc03f148927f623e873493e70fdc1b349db9c56097215fc57f057d27561278dc8939301ac033828e934f007400980d303520252204c1750811265631386210a9a36ea41bc22705b90cb61968d610e891cfe1da83bb17e51c6e17282ed04691c4e249821c8d7b369c11c81331bd517de262807708560d9a2ebc50b08e9156e0528e6d1bf114de03a83ff06cd0fc6035826286d3186431085f6858307dc713808b010a34240af418d8a660a5a0c3c63f03de1c4c747416984ee025a055c3c70861018e15a8a56807f284c01f8a4100c614ec51d80ab055e2922031c0ab1492018c0c38a3d031a11f41a386ed0cfe1b8c385803f14820b04222839311c204240a2818302d236ac521856b086505a60318187082a266a055c063030e28f40c6847d068e1ba43aa803f14820b0429888e10ab605142eb4063830e28f40c6847d068e1ba43aa86ed0cfe00fc520806314860f1c524853102d1018e0c38a6b147a063423e83470dda19cc371870b0dde00fc52082c113aa11142248063147e0da41b18ea11ace28dc02b8a4713fa09b469740638876111422483f1071e26941c9899508be14dc1f483e706ba20dc4d3806303de18fc055403f947a111c160818714d60cdc23e818d007e3b646d48a490a5e378c75f88e0807f0d1c37487550dda19fc37186af088e111419f8d731476080c1c182c113aa10ec1de83bf14862924299803e8583111c22280df01ba29047548a3a831b00bc5094187831a1af41d380fb088e11140c3871b077628d41608a488e370e9c2238445147a2b2c160c241073e36a400c846d0581) (ReplayFast.packedGroup 6 0x16f4469844d0e5e1aec15e88bb0f2a39b23c9c7970f261e62409c081048e00547b282a705663e5c26482751b7a354c69c86ab081e13d43dc48019032200440a8813061239b23cac8b90612211a3c9c7931f061e52478c1fb1c6603546df80af016202cc08d846f0d1121464788f948f7f1aac3df479b853636f23c2c85111be1e6c3c248ff95220fb23dcc7b90f3618146b688cc897f07e4707436981aa02c40598b15037b2c9c629823f17f9020658c81bd081e0da400a8aeb11fe091c2e980c31766314c5b78b2710b200ac23c823f17fa12fc0404aeb91fe2c6462a44bf802a1264575828708de12fa47fcb191ec921664638d6d11a5027642c809c8ec71d8c79f48fb83ea07a442547b98f723812478c7631f21216e42d88fe90af23ec42b830911e12c6624385d68f7f235430288d28f731ee430288508f7318143c288ca867f34246df433d97962f441d78bcc848f0dfc00a86210c321efc58c808d010e023c5a585670aea15ac3dc85fd067a35ac15a82b71b1211bc1238f5301a2034c218862f0c421dec35283ed1b66103219ec619163218843dc85fd002a1efc5a5856b0aea159c0478627056a0abc59d833f067a006c70b8f1896973dfc58c454d8c42189c24c8239162a15346c74b3b8c4e12646c782d904692c663df80151ad12c5624c823696270f047b34a8f89ce054a4b2c96507760ec465e496599720ecc65a48f38a6214cc59d48c391862c4c58a83af1631230e46183bb07622d4a461cb5107662d2a3dfc1530f73005442047b39b420ecc1dd8c6c8f57004c54747a590b625d23d1c5310ab9168e25285a28f43190c2d3479d8ae61e723cfc6210c3217e40a9879d8ace36ea3cdc8cb10a20c2446147898c863b823bdc4f31d1512fe25f825f11e611d2040cc0f01022dba2a5c02f077634a2239c03d0076300207bc54b01ed0da63108619056e17e2040c4b104da016c71f8080813b3e8c43e401586fe02740fd82eb07ca0fac1f4837d1e9a3e24317862108e614340598e191ab2083410281bd0486005420782871b660c0c7d385670d4a363c20683690ef631645da8c5f1b860ec43df4369813a11cc1068fa70ace363c10286270b1a0f941f583e91f121ee43da87b30f6e0da43d2477b8f120c1c3cf879b0f461e843bd879c8f1335b43d54473813a081423940158232081400a878888e70bac7a681fb0c4e090c2398f411ef625946a98dea813b08147a88f89047a030c04e8f031e460fb41e782b518a62c9c62480531895027604e8f89037a08347938c1d8166144c286862707da10c460e8e3307be0cfc1cc8d8e983b10c41f6862f0c5a034c6ac8df31e3102767a8809c901b30441368c648d8f09a467b8c1c8d57203474342478c4218642fc81531f5102767c4809d03f20df410286190c4217f42078d571e463cb412386aa813b3e247d58f4d06fa090c0de82050a2a12fc794809d0c42186420785f90a9e15d415783ed08623c6469983fb1bd607843638f9f1f393eae15a8fa69f53159c2874fa79f123c8a237c37d08dd3e963218edc9f47251418688fc9f3310544cc4f3384160082794c6210c3237242fc85fd0aea10c2707c1ad02223ca2363c97711f221e44b9893f061a1b1a6e2c97712da21e44158975126218f4354c0ff03c61aa2363c82b12da21e449f81671b891aae4bb89750c7a25cc225872b1abe23e448f896b1f3224fa123cd6d121626944a98997124a383c12386c70d5638da796cf2d056239c2743ce871e653e86184831311dd3e7e6b68a2d12713e7642e8dc31359168e32085a306653e6e186893e91eb03c41cf485b91ea216c18388729f33091c71b4bed97da0ebc5f14f5990663d6443f4f978c42186415a85fa9e8718843138f429f2b19141994f93913a0c244b14f199e320fb27c8c6450a453e262948f889e07188430c8f028f1b1e345dd4f8f9de23e363b085209e333c642184e0b9c1635327c5c20d040a13b27c4c205096a08342764f518c32189c1768eee91e70a8c4b446058c861812438ce2f089921664798871060e216279fc6450a3d3c7630c86271ddf15ac2d948f586260c2447a48f386260c244794a2d8c8215fc5164ee585c23b924b4cdbd1dde36724b2c15f1ea23cfa406ce8703da079c40648a7914e0c2c18b8870914f259418488a08f13188430c85f902a6159c6c746d78f1e1e2436b439782f20e5a43ac8a706160c5c43a48a7914e0c244b4416182c23c727c3caa7085d1fc63e487f09f0b12f41ba83609f070c2474147e387b6050a2d1ca390b451f2e09081b48f931f243e583110fc5341668286d69eeb19047ba47c986160c5c3e44473826a11ca73fca391cfd3e0625a84e89e2307cc7884f7f8c42186413c85f89efb139c23a4f5f8ed217926f5c62f0c5a3d7c6f5823a9eab18847aa84e502a636ea07bc0f707453dee08c8da28a9b0a7c2a64eb5801e3ad2776c5331dd93de60d983c903593dde08881ac9be70f6c6f94f198c42189c78c4f758c6a26326c2c4211b093dce14d82549ee312142744f6f90fa2514188898c9edb10544b84f699ed2223c7b5c30b10d93da6783830912b1399e73389b29ecf03b409142bd82520af21cbc39708193d963108619056a17e27b1c63f0c8226221cbc40b072e10e27b0c0b100913d7e0238d909d0f07d40f481ef100920de41b8e8684cb)))) (q (q (ReplayFast.packedGroup 6 0x38d627e86431dba24ea717c6431c6a24ea4b2c3f907390cf64b2833c9c4303dc548414f829e07b4726429781ce0a5a499c93303bd23be7108911061623ba710c315060e256267ac48108fa120c67a4e1f853a0b5a707c6210601382e72181ac8d3336ec296421d8d320872702c219126137ce015819101051d463a88d789bd70c4449f47c783da07c43e3481390262d5c0ca8b709bc322144cf842113353716100805b0ca136a672b87349b430ebc5248ddf0f450e4e29883928e3f24ec6a78f948e2b1c7c38a4d9983f2023c0d9417982fa05e26abc2af06012b3e0bf85cf060128e657783b1159d167e51c859e9a8f071c0d6417982f20082697c1d1081933e60bf8e208b8f171c2e584748e1f120c3874cf780223a62678c443087a265a65ec43f087a269265cc64b0bf10d66221843f06b132d625b84b90809326e21e899a967700b472a8b3a983b11ac2764c018032048a4dbc443088210f44db43598de6194c37f86e306b200041a24b3b888610fc59d4bf7876a10925e8c3c51b592a2e1e28a8a884b10fc21e84248e1f0ebc1a3870f087e1104298838c884b17742124bcd8ca60d325e5c443087e12bc1ab4b4b888611047594b3b80ba0d6258cc02f07620d0c387843f0882037c1c74b158ca63a7247bc03d069905ae68b8061049a05ac32842978a760a5a346c4af06b9042e210831711ed036e2ef847f09a102b6056810a81b3036c06c80dd0d192bae194858b0c612b0626e8e1e952f12ec2784a5180ee2b022c4c5890b6529060098a5093f333e411d49cb93960a322a1c5470a8618c24e8c0b7051d272e05b82628a7f14fc29e8630937707c43208e7f0665263e0f2831900fa06724c5c111023a374a07cc30101f2173c2e4839c931302b46cc46d38c8e1b4a2c2c5870b0a11d24c2c4df1ef9258e3268dd70b0a15842d94683809e05443418d4c9277190c49d49458c7a24ec39787310ee21d742ce893d8c1a149249dc1f308a524ae24186e10a66376a494cc5118aa177462b48fb823206d2085c4ff1c72042c14148f1826a057a28ec51d19d5233e0408c6f191a0eec5de48bd876e31b2275c46508d613aa45dcc6f19060ec45de48b9839207440478d391eee047474948a789820d82452c42d0bfd227e31086150a5921c603d827a90cf1904369c1f51c15042e36986ac820b042c0018104908f037c06e8c9a90330c2c4244815955a34e421c48138326065c5da48019096233c18888bc8f830c2c45247bf914e3dba3dcc6430c7226423dbc9cb13a2106c44e47b5805627e23d9c63f1ee91e6631e8f628f2f163c74447958b9e39223c9c5c91b511e362e18f128f03165454b439b897a34ba09dc13b07351a5610186948ef73e9477e47639a6a0d023adcd6d11f11af635e884c8e4b25d44aa830911151af645f8309118d18b625e83608b7b23e47d088548abf1c94373454d87662e4a291c96d0626221228eccf107622fda1b4c483005e0eec6f0855e85131ecc3c68da0848f0a9c16f409f890e0852040c08117860ed45db408187720edc63a401586fe005200dc4a511190056123801b11e23d94123801b11e20ad431086190bf6103c1238081003607ec237815b07ca0054171836905de1324144862109ea354c06a8d3904ea027c181854d0a46262c4c484a50a39148e2918929127622744b1821906122ffa291c8510c8a148c0f3875b113e219c3b884a51be115366b684bf131e24d44c2887f128e3d8c288c323025e1e0225fc6431c5e3bc2237c0b301a90da60fd862f0c4218b430c8d530d79054e184895280370054040801b02a6188430c85f90ad617f42ba854f048e0fb41b4851108de3d9425f8499041e0adc6e281f91a7236d40e8877a86d3188430c8081003617e42b5857507da00540a985fd081e153c144824709ea0df42888f65097e35b42a681e106d115362a68f950c8a1b5436d8d5f0eba1494252892b127a26ec0568a40897f050425f4499893208d22a6c9cf145a24ea25fc627055e0b6a125c7631f29006e00d82471e3a0b946a986210c3202042b585fb081e132427a83e704ea0a9c15983031a721aac12584bf12fa20c44a2887d01fe2ed45d182f5176112fe42885bd137e20fc725889c849735b4302893510663d64787401b848e0204144820f1aa638cc1be82750a9a12fc00a84e704ce12d46078b271896314c6248201047e0cdc248847d17fa126411c801b0a2a005c6c7827d158a14bc62684b31a8e092a25fc0150992188430c84f50c4e0b6c25f82af055a17ec69c840f0d561e4a2a6c081048e354c1be8e3309ce12d4264801509ea189c15a82a705663e5c17882df1a72103c24c86ab0a2a08b460e83bd0a9a1e4e3c987b510a21f023c9cd6d0c0a1eda3c2c64310e116f64288f928513091c14485bd1eca23c22dec2890102091c00a862109ea132413a8d5311e20c0c1598f971a72103c2de8785119516f647d87b88513186431082890bfa103c00a88588a2302cc7ae8c1c897f189c25f4289802a091c26484f5051217d415b81b50f7d12fe2de82dd09321d5a144c6210c3202042fd840f04ea091c6a983031c66132400a84f5051211bc25f86ab0f710a263108619010217ec207824704ea354c18188131e3a38cc25a8211002a18b43138511016636241448f5d042e07844008c1d07920ae4149879308ea) (q (ReplayFast.packedGroup 6 0xdc41d383470dda19fc4128a77088a0e421e9c0df0dda19fc1c8cf5902110dc641283d314ed07565098a7b0566209453b843b088a11242648e811082278450081d5066a11f44f883a7078e0ef422a8d8d0ebe1b8c37686ef0e1619fc4f689d915722b0c55e805d0a62037c6d08d2b07260e44774854b0ca218d42db81e3030a39a40a3857d08c21e0c3be873d06b629ac1b881c293db06447e0810888ab27b44fd89f514ae360c22a49f1856621044128ec914ed07560e681d5035a29ec4f08a01156a06444128a77088a3b2421a83c7077a174c56a8f8d15951c8e2418ddc88ab11f422a426d84da1c8a4f0c9f1005e00a44f049f1943e009c4f84ded805e37b2773c02f0212360c1a149a987ce0fa417848878e6219d47b14825881e188c30d88870bf615d47798824910f103c0e681d5110e3b9c4d44f6d9eda21e2779c40f039a075477981b0935311144ccc413134a26bc20b899a8827104c20e84111351104e4cf841313313f160958e72910f111420dc415135e269420d8888882b10544478413110d105620a84211351209622288251f333f1420f8f989f8b221c20888849f8711c423484ec9f83037c5384d8d807a29aa50ac00f142920964448d8d1335200e4128803061620123cbc2210f2e082c10681391b1e398277ac5831de915b62b6856308e93efe299847f0bbe12c42ae87651a2e1abc3ac439181be0ec41c84fbd89060ed42ee865b069139be03e8e6e9d4f19b4753498f8e6624ea343c687131d098603b84c504c13eee0b980ce9f730c1c7364fb783ee36cc0d64fb5817a008279fc17508563cfa7d9c3131b853d560458d389e9307dc0e781ad010a022c3164d7183e635c20b4c06b02d128a6514834e9e67170c2fc4ee580d23d2230cc6270c3216ca68cc3c51b3d25fe68c81b88e2b1c541c247b18f6225fa4c2c7b1130939863d88e608b8f1ec42e346998f621a620bcc7b102f1382e3d88e0a9ac71ec46b14e438f62390a45cc7b11171258e3d889628b0b1ec42c2498b8f62262a711c7b11c452b063d88ac0867f1ec419f479d8f621e723cfc7b10f3d3a4e3d88ee49caf1ec47994e2d8f623d5241bc7b1106d1a263d886888a1f1ec428749958f622652160c7b1058109463d882509c3b1ec47494dd78f6238b26a5c7b11a95363e3d88d8e9b771ec470e4d5b8f62375a68ec7b11b751de63d887788eaf1ec43ab4d0b8f62356a684c7b11a3927463d88d0a8c5b1ec468444f38f6213ca010c7b1004111d63d8847489ff348c72b862d13a10cb627f832c8db3129436c477389021dca7d8c0dd0a661a527c4c1d31f1136160f48d848e3f07d438f49658a8e2592524c48314911f1e0fa87c69c3f07c47ca41398272387a3dcc6470f71374e3d88dd29d430c8c7504d858c72361200fc1e3003d184e22086128d4b15043524a8584022a127d7c3a707451ef631c84528a4b1294292476f894a1ef238ac7150edd3eb62528dce9df73bc46c44ef786020bf42618ef69b9f07d427d87bc96a716a42d6863088b7116c77d4b3f8a5214ac29f48f391e62cfc29d8b52939b00a475244238832108c20f89cc9027204c6e74fab881a101c2e184389c03236c42788c91e0e23723dec6451c011ec63d886d30f793ea624183469f4f00f471f4f779eee312a1c2c58307093e9632685b29ddf19247774fa3855e0ab41444d6f805235ba7d0c41d1ad93cc62bf8f309f3f187c2fd46558caa01521c2c3851de93e7600a85e49ce707bc7394f9788fa2a8c2488d489f2710b41e64f9183f2023c2374e2f83e638ba7c6c47b0d953d7e7af872c9b0f14ec6c34f8983aa18c26c3c0e71a270bd414c8d131b0d3e0e0b982fc9eff110421f83949efb00547034f778922364a58acb150dc53dd624087349edf120413684d31a6a1cd26b7cd6f00a93d9e15b81b49ecb187c2fc4f6383e6032a7acc18308690e2627d8604825b04b41c483d49eaf07cc0668f518cea1cc449d4f4d839e071c0d845fd8bfa18842964f41817e180279fc1f7023206c2796c4831b413ca60b7811103613c4e78988d29e4f07dc73b4f2188462222200c63108023c6278ec5f30bda18c278cc54307453c4e4268f0711b13c3e21081e91b1517461fc85d09e1b12d425b863082a304a40a849c59e9e3c8238cc4650e3125fe6c7847509760a3a4b3c89512fe26fc78389c4916312d425d8e0690e722bc45588451e0e22c23e0cf570f8221cc18b89668f830c243e04f038a820e8a778ce5f1a453b861cb843480df12ec0374edd805e0d12661c48308fa330a762c53305313ace23e849315f13a664e4809a9d17022467b4a4d84e63bda3acc2f5149a0932037cec504be01bc14847078bea3dc22f2c0b3052109de25d827707e10dce2be812b09f6029c1b9870707a9147e2f287590a3d37b66f681048d8f1b1c5b44e898b2a3c326c9cd9313f90c162e683049d0f122410a4e7f89820ff41b34e5794a236941b14e5580e20ddc1b14e3b87fe06842184ccd86d62a82662cccd07763312380c26b09ae1c046c3419d82ce0c440ce4a49876a2922438c4471c75091612284c910e139362a282a49c9711a4274493d890a13b20ddcc0f186e0bd462340cf83f206c2064c0c90376033a36cc63d0db21b6c3b8875d127a1692348c32302521a426fac5c91be9392601d8e3f88fa1bd271ccf8d1bf1) (ReplayFast.packedGroup 6 0x3f066f0841d083e223a6c5cd8b1e1e07bc4034f5f8c723d7c6fd487189c2192c6ad8d0b10e1271e4e381cc9f331b4c4554d85862236127a7c3f708611dce2398772999f333c47e4f3d8a12126279cc3c5046d3c9e042808b0041325e64b890a9e3f04fc6b14f1583ce0cca475c6d3122d0536475814c8adb15b453d4ccf9e2a24624b1c111023a00823b1c90b1cda23e2269c4810ec6134a2c3c3fd085d15b64b185871ddd140e28185050ada1862663c217046a077e1a881de992f3c7c4834bd7998e2f5c6678723192d3c764a1830d10f516de72185b690db0c1c189886c9e33173c78b498192da39b44cd44199f3226944cd84191111225e44b89808b23164424e4f17881610341de8d9a9e273c4c46342dd933e25b44428f071335091e12382dc9e1b0a6c16f4ee993a218b41784cd188ca11b42bb487780da0ffc1b1486b9dd221dc435830f110533261358b6a981300f401d8c0880831ca40204bd999a233245ec87231931235e1b088d706c5097e12f825d11af119c0088214902f205c46988d70ed2231a779cc63165208fc5ff4b69981e31541358c46901b2dbc62a826f188d1b1e363880d16d138960fd8e251b7d21de183831510ed23be13388ef127e0c3c4bc4ee986260c64186894a9dcb27cc1444ec988fa11e46394cfb9c3a33ea713ce27189539de4cd8d6d12d939a62c982da9cc7164c70b49c188922702728c1cb03b2057a726c63d0b49391e03683789c4b046c3444df78c5213b26facd1b00623b926eec61f1bb937666ec85b30b1608ea6b1c0851ac5377626385929bb7192c2964dc588c2026a575c01715d536ae22a8d9a8f6f072c0ee80d4882b10543db4da7888e090a119c3c50465368668d8461030136360ef84469a37034c06881648d1f07243478d1a9b07164c0e64cf9887210d41de8cf89a9f162c1728eee9a970cac0e682910b26126c11c4d2f85c6385a694c1df047134560e681df0b2608e2688c3b70ef934263be83bb19cd34161758aca99cb12dc2e48474938f21c42c884748f8707bc3e149c188aa0f3244bc89713823c1c4e34ccb8b8e3ce25fac0331aed2fc61d883bb17392d960788d9a96c32d745b283af16c12fb62438ac88b27164c2c7847497d3171c5a9c1790815130626081cc967f119c1f8428d87760ee4672406f80de0a3257cc4bb08e92bae00e814295ab16ac2d881cc949b29342338d6895a3121c2784acb8392075c347815e8a1b14346c7879304c52b0e00a8f2e957b21fc1868946957307dc0d64ab58c3a18bc2964ab19bb604222dfc4f10b7e11d2557c5850b652aa60aa815902c92a7e31485c109e12a3624e8d0a950b165c2e04a839aa634e21b8c3030b9a0dc253dca1f0c3e3bba53bc06b1dee097203ac075158929c66de8d21105d29ae19b833919951e7e325879f0a591806300838085a3085c1a883d305a218a423a4a65854a0ae252bc4350872171c78b4a1f8ad619242fc425984b20dc610683709433187c30a85b2942706a40d18164836f10ec0db842e94030f8473149fb93f60c54189889893f7260c18c887a93f336941c049f5890a3cf24ebc4e10c9600fc2f489d693e312444f049ed8bee279e1bc838093c311f457c49d988c2025a4ebc1df08e9271672181648bc717742f18c66926701e401044058b8e101239dc4ab0e7523d62988a848807100c7c4470189621c0241ec5c7081505ee0bd883782ee0082417c20d040a13c2414c1c91c4920963268de88ed33a3c6a78d4c8d1f043c08d8dd28c6b07ec05981648bcf0d7c2e58d2f06f116e61718f7a878b011c0228164830b0f147634041890600b4299833701ba0eec69687230dc21b8c37481e31a520614357875517e60a642ae81290b7218d42f38d050ed23714020868e8f0711ec68846e187761b846c18fa88efb1df43c18bf1076a2f823c1c3a907562fa23becbed17e91d0e2e285fa8e7b0b8441b471382fe0c0c1808d231bee33e201fc03f167d1b2e01f8b528c6300fc4e24629807e3c32200c03f0801188e01f8f188c3700fc79345c1807e3c722dbc03f1265151601f8aae8a8700fc726453f807e23d2230c03f1e9d115601f8542889300fc29f4447807e27e2222c03f15d510ee01f8a8c87a700fc2a24391807e39da1c5c03f1a9503c601f80f0855700fc2e041df807e369a0edc03f1a11075601f8742839b00fc3184165807e077a0a4c1750856391a06cc82f107a0c2c41440638a760a6201fc03f01b220941de8a76807f00fc554882514ee1114031803f156203641d38531153e120c1e489e11f521ba43aa855d0ba60f4c50c40d9807e076c22381cd029203640af83ec81b305244128a77088a03646d5414980c618a401f861b0b65036608c8430807f075411e8a13048200fc5328a7b08fa00bc19a81ff0556209453b843b13ce275c6c6838b15060eec7d486f50dc61bb437486e51a2a1c2c33f866b0eaa195c389821f00aa12a425384fd014a15fc0a28149028e16642cd80d91b56194408483bd02ca29c43a087a30b6e0e4a1c5c82514ee39441e385af14e236ac06f83b107150dc66fa847483ab0dc40ea8a1314f60acc311861b056a27845688ab50bf22b5423c85df104a29dc2228435085e060c1de86cb15950dc650981d5056a186c31185f906e2209453b83bd1f8229ec23e8a13005e186c31182b50bf2))) (q (ReplayFast.packedGroup 6 0x18ae00d885f0f9a222c71a88888c4f187c313862b138d18e64b587e9105625e40278638865b25cc49287f7065a265a0a9c97302a622222e6c5cd1fb518c610b83510352068c1e2851c8a9b375c6d1451d8352068c318417f8a3a33745f783af17c904c62e3840c81271a9c04990210262024c35381191f6e1534270817e8a9b1e7c098417f848635a2098c0930d4e046435380931b5e090c098413796c22fc42a68b9a82633acc353809303ee06ac0d188291ca2368c478813702620fa4217837b02fe35a4805846914c90a864368f9b10f105fe6e487951a4605fc56782a11e31024e0498eb286270c4c667498d8fee01f444443138626263418c887c86270c5418988a0956b07cc73745fd9f823c844d740938126090c42040938d4e2ad46d880930ae3192c2fe40938d4e36cc121837f0a2e024c44f8303037a20042b84c29896212bc6144db18d4e0dfc04c8db11e662ad61bf8e1500ce01a455a8aa89b631a9c8078db11e6713948124db19b620fa421c864b073614b26d8c37f141236cc1f483e5087210c43258f330b8627ac206459d8c7e36c431f859ca0434084811502786be10c2588c02f00522c42812c3e90871408608c9020a04704647db50218122022480fc62d1b453afe20f8d6c92ff104c4cd440187b21002353c97f0b32314c6248b2717fa06f475f42718e5a1a9c138501d959e10ba7cccf99115d406e6338c650bba3182723c0671c8d3ace0de851718922c9c5fe8c5316de00947594f8796de303c1348c4692ff06f41218816808725fc0214f798fb21b4c3ee4a038962280a038c07106cd35ce69a83449963234c46c884d1b0a22fa1e9c3d308920ae2603c2b70bfd229e73a8dc9114d2d061e4843893c30f841ec8f8692830fb40e38f7891df23bc6b9430f861e0c544a0457199622d046558c0700523aca22dc34508b627822b2c5650ae211d245ac44d1a1a3d8c72280a5116937b62308094910b22144b68309129d22060c18dec90eb21d44405019806a027a0c0c0190301405e442807d0fe540560d58098a0272fd45b44f1d86263c723b0c9051d1e1d846e350119b8623e2807c37f0131403602787f68303005c0c083c480a300a4028500b891235a2660c47d0902330276cced912e9402607782a49ee700d410a4ebf8926364a700c4cd0a412f8e27e8604939f02cc78d48d59d7e23524c9c3c7087120de17f830104ae20da4c1c8010f822f8c252888092933e541998799139d220644089490622264a4b0cf73106e0bf24a1c95912f20c24447492192c21fec4c183111285086649a88cd043224825f1c8010f82129443a4967918e1b4c46946398c7238a24b0c7fb062e0c244b04897912e259c2528e0090c313f427d886096bb2f8c5ca819516b9220643a888097c7065c0c88be29f733fcc4b6899b1f72253a6a3c1cf1a8d401e0bc840ca00b0edc53942dd919e0b72801ca611c43283c53f86e114a537de73a82a49bbb189c6ee4def9c420fb2465c02f1bdd03be07788ca99c30dfc2774abd957a216a66dcdf709dd1df65da8c5918ce1b8461c44bd99b61df41dc8ce086c312f41b04ea3976e0ea45dd440388063f1a6c8c4bd06cd09b61368c0e99c7364421c473f8c9216ca260cea30e7e338a25ec4bd09810d962338364a003233c1fb82889fff0fdc1cf4a5994b200bc0168b56888b11146944cf389ce2aba39fcea30e7e0edc6794d838c9217ea499c3291b052256721893290c72b3c528417790f6202c44a817710c53ff626f85931ff533be6778bf29ff700542e04ff9885606d27fbcb79177e32446218c710322177c4954ff594a22b3c75e4ff3921e207447c876912153fc66338bb51fdf0eec62c4fed9182232473688da9fd7315c5d983bb1891230646088c90616237244cc5a90b5a18a47b8486f98922ecc1d88c4e8ff721bc44c830b10f51fae3f58d6d0ff53fa66c7829094b32dcc0158bb680832dc452c8c5b176a319c61c804118b13f9e4588e07002a13a2671cceb0772338a00dc01b11153c3630f8f0c9bef12142f78df69fcb077c23a4fe387420a227f0ce8907d930762328c1c9c9711c47254fdf92ae1c9425286bc9fbb243445684a5121d134e25784d29fb70a6c17f4fcb896628a23cbc2e10f2d05de0f6817695870dfc56146e1805e1b82495c3bb125509b6016826c8b9317247e5409384e6024a5fac27317e929361398a4c8bcf142c2f34635865618d22dcc1350b71077e10b81de8c6f126c0e6421d8c6e147a0ffc1ff043936a60148da89d1b18f47464f6f89623dba0bbc4fd10a105ae100816a81f305dc07c4dc78c7a371a34bc23f0d2d3f661df8eac9faf26bc4b9830b12a53f562718ac11a3a1272702c91f1c0a231a7e9c2f51f613f464bb89790aaa25b2060c0c102c93f3e4bc842110f10b6e4e882da9a23375c55c4ce1875a34446704f69802e08da7aecf5b1b75339e2068d191079232e0798164918b22e47ae4853988e20663df8f6919cd2006400881886630cc4465484b9aa63672400c801062e0c24462481990a620644254fcd85420bf20cdc839033625ca7e5c2a305fd066e4d788890336266a4afc9c312be0c2c4be4fc98bfe364679984309a13099400b8d909007200c41d441d883a25e20f7c1ef1055339e49f8879062225e266dcce71a12336c3be4f0b9e1610d27e3c0f10c45) (q (ReplayFast.packedGroup 6 0x64c5c1410f9cd234cc0e78940817b0b640879019017a0e0416c84ef021e0f941f48c1d1f86121c3ab884109da175c00984b91b36279c2f38829023e10c4428410f817a0b641c085bd0236043c05c858e8b7b0bac414858f890e3e2c2eb84b913cd045615085bc817b02f408a82d92031045605e82d9183a0e042438f8b04160acc2eb8ac9097236942c783810c562c4c1218019022a23fc11d458f8416044431544bf897625a431d42018fd62b3c5bd41fd90361b4c40f40f391ce1b4c47640bd85b202f40798c1d1f8613bc2648487054e1d5c42084ed0bae2b24690800f09720e044f3836b1e82075c08f823704020bc4123809d199e1b4c20784bf1579077652080991c820a9205ec2d901e63f0c2438ac904821de47c584b9054e29c42eb820b09920e044f3836b0c56072405e82011482382c3558d5481e70b6427784c9090e13b42eb8ac9097203cc42083811b4a279c0e8811f1b2e1aac6aa8c4681e70b6415c858f0416121c27684b90bae30740fe86d1070218ac07981dd01de02fc6d341dd83ba279a368c20b090e13b425c85d7053a0e04315c0b913cd163e16c84ef090e2b2472084ed0972175c15c8fc30b1e0a94520811f13cd163e24384ed097213bc3c68fc3053a163c6f742e785ce23c22c7c42d14010b66040862b204218ac464811d0222248c13c827505b2374c6d1828f034e3cd216cc2050da211b4491862b04ea390446482ad05b208d40dd81bd117d0b66236858f05b11b4646482ad04ea09e431589230ba604840c182670da21e345b78c57189236b47968c4e8da306ec3538c4718ae312418e8a8b09061b44627876d075e1e8a491ce4b0e3223243158121022204741028487055a248c6e987b092470fb469982350fe123263158183057209e449185d311923fe407b8a591766315c6298f8d189d248e3158279023e121c57847f1837a205a313c6170c4d1a9e6288c0f16de315c62486a7149118ae3f88279040a02044918bb3188e2dbc0c8862a924709d44fc48df9b2e0a923f8c275090e081404082ad11be13a469087f091bf09d41568dbd040a02043f848dd99ca0c0a115c22b009123362c98e928fe3311c3f3cfdf18a51f465ea828e8f931fc43e487e706121f4220bc41712f901e60b88078917b39d479b48b9847e2e8245bc5c912c208c423a43999d8e05d41cc48b38446094244ecc45190e307c6c38c80910f0ee453541ff80ba07fa43ec179026121a66388bbf19221c8c62143318d5613242078d8b0661218614d8f0d05fd217e0c0823690a310641ce8e77056a12f2427c98b023d21367788ebc904318243c2444b910e112a2dbc11d0b6d168631f85a0875731b463a83ab18dd1fbe7458e148fd736945288f408f3322ec1d688bc810309d404041139aa6044c69c4795925e24dc18488688e373fec2f986268a931b4c46344f5955a344421c408184f2020210cc5e90bde159c662415d85122342040c0811aa60acc5418205090e05743db84c91fce152410c84f50869152654186ab0a921c6c409887c8e370df431ac81310c115263698813113a0df45cd421997de3fec2d582f082bb02047198d530f6e056c0ae820505c60bbc70c863504660ad415388b905fa0fa46a98e330c6a132438d81530da6152420784bf043221fc5d0819116cd12fe25f8f8f09fa248c25288b28e37030c4274549919e217a27ac4870e323aac52b883c81030ad404043999b3e3b1c236883c81830f1416480c083c30edc1da8bda81b31fac02780d881030acc24388dd01021c647c08eab13ce074408f8a5705b9020646e82b3070236941b5820f054e08142648dbd0f2a0a2404088cf0bda0e642a4811f1a8e01247218e0b17e207840e5842315aa13d44284549919e10c4800820102a61b4c3f486d303e621321ccc5f30bda132410b81df06a208d44c2871b08aa0b8c27a83ed073210c40c187d50a921fdc36984bf0fdd152646687ff0f3220842a488df009e20fa410c821009e22da466c6d3097e2334027883294d70ed45e9420194d6319c6318b29182230e45ff8c5b18ba11ec60482010a66124c7e548dd856a0acc24388dd1192047c578ceab1f02279a46ec3a7054e0acc10283e707d20bc415d8a5911b6121c46e84e90b9a206246ec20507ce0fa417882a71b7a1aac1d382b3057627e452c88db0992355246dcc67176a318c62c8c3908f633bc1a3425584aa2bc2464c42d0369213e1338b7118c62ca46088c5900b611f46d447d5961a2cac59286e1166d047e0e881c90359044e089811f19f5042e46e88db0faa2324085884e9b63374c1474daf9c3a38626d1c46f13f12186369887f10c21812428c84d0da621444d545158a2a073205cc0b91f69355642686d302a521364ba891f17c625ca315c62b1099333e30b8f9e998b077c4c24c0188722ab45f8c15b157117460d381a102c914560ef85148a8f17b42a385d097df0ca42738ffc97cb01e42794bd59e86363a5cdc86110a12d8668585fa882325cc208897095e3274416f4a6588aa367a4cec99f12da0c2c4a7497d92fa224c18b89c29143372407b82ff05fa151c578489b998a2f52290c4a50a41222e2528d54880f05d420344239fc20bc220bc7bf1b92108c450841711351e563ca899a90db1294746485f8da625b23f9c00f18011e564ce896d0e3e1fca353c02d1d95) (ReplayFast.packedGroup 6 0x8c15a8487105e0a9c57c8a7109720cc446781cb04320f6404c8405030606b43be841312bd0cc641784b9056a0cc431483fd14c2283c1dd8a7e8663187c198443b807e008c1f082b30a523be456682e10b2e10ec0e5c82f096e12e43148f890816072c53981b1083510ee5668ef905c2165c1d38529078e0ff624382a7105e2a7c52984ab14c229e45078a7f14ce080c299881a8663278421c4023804616bc198439f876a0ea4643433180460f9c1f18331007e0acc420809f00260a7c0da85e6853f103c7e18d9b053d0cc629480230b3200fc19885d307fa298453f8369073d0ff626d84e10b0a10ec2e082b3054e210410c43318046193401f83e70b560cc41a88a6114fe278c53c823f11a20eec1cfc2b3141d0cc63148ad0865b20dc0374255903a242c48888e9121e3cc44834231807e13ba011c841004608be15a80bc8047008c29484e109b6192c01f809f054e0acc0078013056a08c417889a907ca0954667822e84ab103c2f6825512d20a7c1cf8dab1e7e0b0e08a8a5a853f0a2473b4255865634a43158d4a8463138426d864b0652164c54f822f88760862114c1150ec5008e01f84ef007e0ad424382b3054e14ac29484f1097634840118219836a204c08a877c804700fc24384f1054e12ec690809f00222b3415a8023001e0acc10c832905c62a7c11482cb0f1508a615d82371d120fb41d388ef11b5086617889a909e906de19a833719a504c61db8c4880f3077c11d403f840a00fc03c82b70bea09e440982b5036a09d410c82af1b7a06f40dd8848807f01e415b803e821704a4161403f826200fc03c8279040a3b5438383eb07c616a42d685cb14c2283c802810a826309e403c83c7077e04c401f84850f961c647558405045d04c6040803f840a01e409881b704520fac01f422980f20adc0988093042e0d440db8079007e140c365822904ea0abc4208f83036a151c623886f133908a621c819b18a100fe049821706a2121401f8576836f0814098809300f20f1c09884dd090a09d41578841041e1f2c0db8acf116e08c20dbc3e918a2311c19887be82630ad403c40d999a23ab4098407981b201e427280bc832f085c1a8852b0a5208a42a1410f846a12646c0863680f303643e784dd105e01e413a810f1b92099c2e48ac1091609542178841032e23ec20c8c5105660a9c0db42559b920bcc1f089a904623e0c754837b114e091e6248c0f189a315c6278cc311e908c64d4822f886a106c628410f80f21f3c26e882f108209d406c810f045e26a4429422f84ce10e411783e5048e0dec11842479bc23f043df8c470566202a118cc6112421f243df8875191a1ecc2aa86d312f6252c3ca8883130e029c288422f8872065e1788196821f01e43e784dd105e210413a810f024226a408f82b90126370475c410f8f9e01e410784dd105e210413a84e301b2099c11782f10a5614a40cb82f107da189c2178a55021d08be3ea9020821f271c1fe83f90d4d01e610782750f9e1374271859300f20a6c45b825480f3132406c87cf09ba20bc420807904ce138c13a810f07d2091c1188593065214ac294837b13822b047ea822f042e0a7c19683319cf63f3c40c8e82853f32c4630829f0f7d091e06c87cf09c6137403c882f1082043c1f48247086a103c2c983290a5614a41bd8933093a171c10b822f065a0a7e6b68638848f200446c852b0a5224cc2da8330846320bc42082b31682065a087c10f087208c44678de08463204c63088cf0ff5043e15982ad1a66398c1f640798f9e138c26e8593105e210413a80d90b7201e40908d47023e091c6e0821706f6043c19686d30c71043e2a4832c80f316e427184dd0b26083c417884104ea043c15382ad053e0a740498ac10462008403c83ec821f16e427184dd0b260ca4417884107da043c0a082b3036a10bc1ef852b0a520fe44e3419b9f82066a24ec1cd093a171a405c88718cd1f560ad8c01036908a611482d080f306d46a38ec100f11f3e06c80bc8d07320c1d78c8c81b30f9c06c86830edb139404040d981b221ec3e7868310820a9c0da88cf1bc206de40981ad8eda323206cc683101621ec3e783eb0a5209e432684e309ba16140db843903062ab420781ad039607342a382a705123fb43ea80d90ef921ee15986829017020434147cf85da1a0e44c88e2821706d4085881311261f3c448887b101604ac34148e384ea238c102884104ce065a471c8e309c613742c28fa491c723944718439085e28641f18aa707420ae2472c439085e392c4718a1907c6346455348e3890e3aaa401c803009e1f2220bcfc1082d0cb67eb832c913328644648d8280f3047c03c4895836a33fc08888948e0f226476a45cb8bea12147558707132610bc38c8aad1c96172c3148f17103e072c73e48c989be17cc67946a78d4e0f7a45fc4db13ad229e69188a690a309ac7df4547896e151a40fc5c719cd1c4e0698da08a1b0cdc51443718a1a3cea12cc25906e1173e2e7871290370cdc7cb4411882225b2151c2a3106d1de627b84f90e710e661cc84691b3d1db66378bbd0dc23102353c1cf03ae2f920cbcc4716de31440cb86a68bcf233c2f347579e6a3cba368c11b032e06545ad462b80de07446ce45e79026224c369887a8b7b2e346598269184d163e47186d311c90b660d8816f02ea0e9208dcbc9195e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c01b81fb0c061eac6ff843103b23eaa0f0cff103c108662bb831f0a9239243e341fb810a13cc1f641e181861e520ecce790fc637120cdc3db16c9055e2188fab07b63c5a079c0f306fe0204277837f01e6020424384c902ae044c1d38d53048208f401b80c303361d5c2f2837d0d56307456487950c6a342c181809c83370dfc0798081090e055c2f685f31f8630742eb81cd07c20f9c170859682bf17842f18c9282b7322c2ef8c8c81e7055c08983a7048208f406180f30bfe204c3ca888f10f20c54102885481e7055c10280c3047a0e9c12087950226354c01b837f0d560b8415385111d92056c77d82610d8e0bf42a485770b1e03cc04e885b17c6086c37a83fc82b704546ce8cf882af354c69c824106fe0bb4102820d054e055c2778ac31aa636746a9803706fe0fb427684b90432170421883d91f55055e102815706fe193c01b8ce30336233c73b41579aa600dc6ce83ed079e045462c8cf516220d14371865318b635145ff40af8cd212a201bc0af023200dc05781d31572023c0ab8183142e402c8014157806e07641758dbe822f39c480e40519c3a174201bc0af023207ec01b80af1e92057a01bc15b03c2034405783e506fa045c1f481fb02ae151430d8a1302de05d46b2853f1e4e00dc057808f010a0fa40a280c3201621046b482a7097a11dc233826300a202c2099cfc3183a2a1208bc2eb015e0b0401a810d022e36bc0998f26822f02bc0868117045237d46d74229815e023c6d741e1950602ba0bcc08f150502be0bc8351042e0fac057837f03c2394412187b704f20adc12e41e182f20fac057837f0102189415a825c82f302bc0bc862507d207ec0f08087011a0344316833f0d1205947b0826704f209cc15b82ad042208a42ff8c47082e3142114c43108720ffc1fd86370fa208d424581bb048d0786405817986fa0dfc057808102ae056c31283e507d60fa40fd8145056a0a9c2618cf508de034468d827302f221dc1cd85ff1c0e193c1144179854e02bc10783eb056a0df41bf808102b60f941f481fb028a07840bc85ff0c9e0bfc114c229097a225c434417986fe02bc0408cf502b60fa40a280c308620fec0bc8037051201420f0c0af07d60ad41bf8081054e056c1f4814517ae2f6427185ff112e078444d44e398522c44057826707d210e42e98ea488df0b8c1bf808103f611bc27144c3815e0fac31282b5054e0df41bf808102ae056c1f283e903f6316431c80d11a3609cc34685ff0c9e1a9417fc28f0c420bfc26146a5845212f42bb468d82b60dfc057808118b20fa421883fb051215da31cc15b06fe02bc0408c5907d6189415a82a7041e055c1f283e91b5e03e47ef851089c7051406186390ee6138a312c205015d11be2378d53046517e62fa88c88b8f2efc45c8b0c8b6b017434644c393061304490431f983632446218c71191e2efc1dd8850853f12c43be422983a6074418f40d5976a317c1d88c58815f0fac05780d51ad211a42338033053e0fa41f2837d0f56026c6ac8d9b00d208a214fc15701aa02bc0fd837f006621048058dc504bb187431285f90b69035605782eb0066026c03681fb0486085c1a88dc502aa073c06883e507d2083406a86a504533eac218841918a10356019809b00da07ec10b83511b8a073c1f480d505720e847d58431097a241a06ac033013601b40fd821706a2371409a81cf0f560fa41bf82b90742171c7d58289086217fc4fd80b198be318462c8ad318b902be0fd80d5016202bc7198e2503f6035405980af1aa608a478d825d0986341a114c15b06fe200c6a983e9054e0ad417e83e50452027c009829f043108a63638228901707ec06a80b1015e38cc712480383f6035405880af1c660bac712431f81e20c7a400ccad19660ebc65547fb8a4626023f6c90b121a24144878fad11f11f567e0890a863f2d9418f8daa8f9f342c6c147c98c4e0f7a028c57700a21f1e1fe8b348f8733d43dfc7bf19d611fc67447bf88f211ec676479596522ffc01d8c59165238fc63145cb9a42172a3c5c5ff1b7a109c389477d88fe135c69a8d2c80a3014401489dc8d4f020404f465b8906196a31ccc7318063b6c59a46379bba34ba315c9ad1b8e265a2f3c4ef183a2d822e5c5c908e9171e2778fc31592237a2dcc6250bf116d61938a5b130629e226ecdbb01a902ee3e380ba83d71f1c26e81eb0fd9164e17e81d1039e34841088961116e01222bbcc75182630ec4288c728a932fec6018c0510a22fe22a3cc61191a322c6208851183114466478ff718c5140e5998c8b18de2ddc7b78c1885bf01b401980968183274406082de89eb106c63044e3964a2c343918b3689bb1f1c05d883089331fa46b687f688e7239c6b688ec887733245cc441d83e622d2202c80310010ff658d8b29166e21445924331986a016c5cc432d8bea02f2117c099035227620e5c2211cbd010623986f48047010401182ed045d06b64b6841d12e502ee0f987c28083008c176804100460bac0d682b505660904153864b09c2072c2fd84db0a520fb42c888710c4e356c5308ccb0862060c7104041804606b4325837b07c226dc2ba82eb09c2136c01f82b30416090415381cb0bf62654216809900820a4405d832c808313244b48ff3054201020e5c61f0c422a320d6c52b056610ec294802305d60fb401f8ef9159a) (q (ReplayFast.packedGroup 6 0x1c944a8864b1c5a16546998141039a0aac14e85c31e061f22125c48b07e60c241258423128617fc207893f09661f943cf87251c3e1b743998df912a512ce254811506fe08143f3424b895224fc24581e30846250c08a84c909ca1c94259891d09fa11dc12544b3822a00fc211894304ea3df2254c423128604542b5864914f6139c26f8aae891712f42118943096a223425487cd06fe04542458081096a12cc44644bd896a0f9c44644b590f212a43e68037100e1da444444a9895221e2228c4231286114408a44a98846250c08a84b50952222225ac0c3007e0f9c24544b38846250c2b58899022912a64338956891715ac3248fc888ef08147ef43f386560fcc4ab432b8846250c08a856b02a611dc50f8d8309ce137c2c2803f17de3fec1958351040a381223bc4231286170c7b684231286170c4b8893f07ce0f8c4428d4f12de1c5443243f38846250c08a83f308a313943258e2d0a590fce08a82050e4a054c31f85990f5a21e449f87af0846250c15086bd1fbe11dc2a783f3006e20ac747886d0e5e1cac264847f0ee21c1438e85ff1c9a103c2bd85791a7a12bc1fa8971084e22142d381c11ba20df44b543f388ee153c2cc8fdf0e4a054c43c81e9127e059c3d687af0846250c08a82a10fd200fc2ff840f08a23b7c71c872b0c1213dc27c847f0e3a34f4298855307e62214213897088ef16647ef872502a6122c01b84770fd1122e19f882a88ef25140a9446f840a0452211c4231ed621e2211c3171bd5105e2fa83c713ea3be456684b51da212140ac86ca8827285428e809887ff05642fd84f082b312dc2df4155806e05640aa8dec87fb064442a437395321bf45508e9d06e63b321efc58b0e7d0f761fb8a508107016c34f866f0e962a6c041831114950c7652282f50d421b3c18e439f9b220074311425387ba0e7c1ef82b90bd617c42b38211040a10b417f8a7b07da34cc1fe81df198e11d47c88de904a627e21fec20507ba103c0de885887bf0f74215842d01ee0abc1ee842d081e0e7c19e8e7687bb0e7c17f85ff03060abc61b8c491766314406e8cc107570edc465439f85fe301c17f879f118a0474088838101720bfc0d5827b056e3c8c4f642659b1e09921bcc5ff0ba234042dc43719e46376a19fcdb91d1d032e0658f6303d50c7e010822705490c0e30b8f6485ff231401f42e18336059216ec55f068d0b661d5839f0d0509b662a8b6f04da3122165c7b703f503a60748d1a85933c7c68142c580ba2bf2160cc5117662dbc6248c370e52315a151c487108200cc16282c104ee12ec03585c505463e7404b42a3844608941518474858b00cc24382c5139213bc1bf8096858b142479742c18066121c7be8a411e8a36c2145c3f91f8d098e26d84e11199098629980dd1561097e25c893c849b00dc1bf890f121a20744568761121507be258824c83db07bc4b981ed107107be0fa81ee84bb11fc35886b30d5e1d2c2318765099e08b624f855884533434064421b84020dfc011420184ea2fb20bcc8ef016102361bc82011fe9010646a88ac8037006c0208a8280d30f7c1f640418082006c0fc81fb06fe022c06880850452274468d8a13072205d472185ff00d2193c6b484671afe3d6c1bf82cb06fa1452034c22d051501060bc801b83f6023400d822900d201046a98f0104be1b1c0d94041854e0234069837f045207ec03482bb003617fc01b80c31ad200cc526846508ee180c3cd8f3908460e9c3e382190aee21743d2831f094a0102034c2a7011a006c00a822900d20aec6a98d9d022a086a123c0371156204442288af1d060c2442588a880d300cc74c401b83f600dc17882bb06fe0234153837d00d2006c3f688728037354c01b837f0a22205c00d8813087207641d3886b043101a60fd803705e20dfc069803301363714035806905920bf47898ef313060c7a046c08d04520aec0fd803706fe0a9c6a98511102e006c40981d91fbe086a114c1fb006e0bc20c6c7bf19da33645f38ca1186a0ce42598fd2811b07ec01b82f1045207ec01b82f1010e02347748d1b01a60344139818d07c2164c54880f10e260fec2ff82dc831b07ec01b82f1010e023477482731a360aec046837d04ce00dc1bf859307da0e9c3e382190aee0c7c67a89830ebe174c2ff878b0dc61ba41de887701ae1abc3aa889d031a1e8c61f4229853a0b147ae421b9fe2086646d8b1118b1078631f81e0836700dc7f9405183f206cc088811d00a107ee15980f283c3190c48d41d99b3a2b3c21a41cf9f860a920bbc37f0101055e475890081e7090407981fb05c20bb41538279090e2b0c2f28a37006608f4538815706fe3f0c27780d301a200dc0bb8f93085a086c16c41779b8a026c3d58aeb07ba17040ec83cc82af121c13c837f09da12e425b8fc315861794264803302ae05dc0e78f611c8505de042837f09de346c06784f30265055e069803706fe37143d581e102ae05dc78e885682af073c0ab88ce83f70a9c106820501e600cc120823d043207ea10dc0851ac613cc7b0421981a2086c1d380c304321e520fdc0f301a20a9c1068205006609040fd821b80d6276c04d817306e2179477b41fb81e600cc17082ed040a0a9c11e824103c2086c1148f8303f6033c467817512be104c2a3422985da0dfc327831319c63f044678546843717fc0fdc6031a36) (ReplayFast.packedGroup 6 0xfc2000c3350a66080c2ef847f095e291c12e8d3d0e921d34246848f0dde1d542ae8559075e166c250849f06120004001800506ba3b1419182f71e5605b2194c5df08fe12c452587490433345c3578218852f2f1c5f58baf05ea1c0210cc5330eb1059615a82b3050a026c153816482ff09cc5fa8e9f03f635aa0b2c4c90bfe2f0c2ef891104e62ec4467832881eb0ad41598bc307e614cc10182a7074a0eac1a982850bbe11fc1ff840f01ea21442ae8ba714161d9419a86af0e1603c45d68eed052e293c74d83ef07ea354439084ab0d762ea439c84971d2103d615982b5050a0eac15383a507fe2f0c0bf83af01ea282c0788bac81eb0ad41598bc302fe0ebc036828507560fcc1ff85330066177c23f84b105ea100475883f708e2395476783a3043213cc4d380f502ca0d4424b8a2088030acc5dd417f85660ad414283ab054e0e941f983ff178611fc5308ba709620bd40788bdd17c22b94248817e87ff2f0c26485ff119e177c4cf43f385660a9c5d843ab854e0e941d38285056a0acc5e1832917610e9613984c510c60fc2142c2b31769026e159809b176908b62ae8ddf0ebd0866101833508c61a543aa80d71f5e086204dc26707560ad41598bc30bbe09bc1d282a717622d5c5db82030a6629340198d69177e1194586827d00d6283c133847f005208b434b8fbd17422ef414284d91426026a1d5c2b5056609bc1d28a0f16ae07ec5fa43a585662ed41358ba2845b0cd423f84cb13fa1b8c37487390eaa08b21cccb4504d62c7a1c5cb17167a2d543708b4e850713f4141432f8c7a1492195cb271892312c6298b1513f90ca64288ba2864f12c419a80290ebe364c75286e30aa23aea074c0e91e49041e06e8533020d0bc6216842b01ed074e06e85331a2503ae2f8843881d303ac0748a08833706a40cd8a12838b074c0e242a386fe0bc20adc33b02b504ce2fa8132850f09e415141eb850e342205dc0bb03d505a61008168836f0ce40db420186fe080218fc1190b6d0c2623c845a85ff35344a442f9880236aa0e2c1c508050bc61008fe685df023c028411b8da2046c5c48191179d09d63b682ff188e054c17782751b2d0bbe01f82791aa50b3e2ba809c81e33ac41fb84711caa0e8c4d380f0859b11f46f180071b5108ee01e8eb71d3908d62ba864b09b60dfc2708023046a14a4049823b0bf61f2c2e281e68477085c1a883c90bda0f4c7f24235846a0dfc2728099085a138426d864b059a141411d42cd87c213941bf8017013210b452084e109b6192c4e0802308ea0b341d2857507990b3632585c303be024a138c847020506be0e881c9035d08ee2b283fe834b34cc168878082f315040cd415f89e61f220adc2031dad005e0918017013102c680d815f02b5005e01880170246025a00bc27102460adc15982ad0356067c0d2812102f2118403680671dee005c12188411ee617fc234819b080e0b6405881bd1181005e0bc812304e20adc15982ad0356067c0d2811902420b3c230806d00ce29dc00b846d183a066c2ff84070599005e0bc801705de048c13882b705660ab40d5819f034a046409082cf00da29dc0188be9047634cc1cc83ed0f9e13bc16642cf9dee0b3a177c465041a08da167c01701260bbc167846085df19346ec42cf87da0f6c16c8fb882f3048c0d28271033e262c0b28111024206ac15682b700620a8c2ff82cf071600847c18db100da1884205817907b63b1a167c3c51c56383c73042cd85b225fc2a34123840a048a163c3c919ed0aee64c85dd1929048e13c82b704e60a5415982ad0576048c2ff83c90fdd048e0188c47164e315c6078c55186e21441d3812301d63f3420242bb855a0acc15b827304f206ac7c185ff125206ec4ac429584e200c408c815484e30acc52a423586fe18bc30e852d046a008c7278350846b18bc30e88410a5905de2dd829505f104560ca83aa80a32a0c6a98e3300a103ce66f8ced07662f9a04ec13306fe027408a8487056621042f3861d01e504560bb809d84f20f9c03d813309920dfc06880d3183a3f0c243884104162b242f38d0b0486350c319861d046a0ae40908115013a311a08ac1b3006e1aac229811504e108d60779009063e0b3c230421989061572099c5ed0be60b1c0ef813304ea08145f78f7d046904ce21685f307ce0b1c10b83510bda077c1bf83e1090e2b2427685d702660aec1688d2104310b1e177842d058e090c161c1fb064e0b0a163c3e705de0c24216803705e200547ce82bb0652170416382cd097e218410cc3a70792045410c4309874e030c0de8c4b18a62c9c7d38c4885df08140bb83e7006e1fc20bdc17b1b2d0a862ef831c8497384419741e7988e054e245815306120fca0a9c14f104e00dc08a84231286054c4ab82ef007e29ea0a9c1150b32114423b893f029e209c01b87e508a21c9424581e70f521e9c21182a107d2054c442841f0ef625147c784f709f2154c2ab8d3c829f11bc12581450916053c43282f102520cac18481530c8e169c1f3894e829f1af412582e512ae0fcc0a9848b061212d40a787e506fe1c947d6837d1299053e027814f032a35b2125c1150496122c25489570a9e108c4a18575110a12d43548865040a12ca25ac64107e512ce25486bd0916108c4a18575110a03fc4ab85730a9e078c08a832907e60c2432085a30eea))) (q (ReplayFast.packedGroup 6 0x53c64641d983b2084c108846908ce0ad401187c3007201ac05480010566037463a8a7f022a323414f818311960e9c1448eb1033632044e782ba853f37fc0e1829e8577078c60f41d9856a008c3e1803900d6000405480dd054e0acc63a8c7d14fe324408a8491191a053c0bf8d69183e0bbc17a84b103c62b946408c87077a3d3a0a7c03716fa2a0c6a98191100e07640a7429f983e09fe64081e39eea1a741844039856a00e46334195847e1e0a01cc02318ca00047f78195030602a4035800118b214cc0138fbd058600e42e98abf0e1e3c2455d403988fe14cc01382c31a5a152c2ec85d50dc600e4372419598b202a43708000830f1204380406b8152008c00082b500d62d545a3818716420bd469286b50dd634b45a74187804601ac5a38001054e0ad4159838b030606440e18b0680d72ca40548001030e078c299847f0bbe0a2c0358b05032209bc0b6831d07722c7c5a683dd06362d22035c00103c602a429985df0516061c0358183032a09fc5a6428b805e0eec161427f83862c7c1cc885103a60e9c7a78b4880d7078c2ef8187015200043708a6104fe01ac58f839905ea0d12035c033054e0ad40bf827300d62fd400281c308ce08343018301035233f44e7862107220a2c1f38ee884ff177c23f80a900022d341dc82cc83c70ad459b41c3806609cc7424187800202a406e82a7056a0acc47988c3030e070c584802b0322042433d86e914762d420e1c2b5000202a406e81c305321adc3768ac716a1070e05482b505e60bd40028b22830f0acc15a88c30152000423f85df02da177c23f82b5054e23cc054800110a215743b2876b0d5e1bac6928d2d05e62c1458f8005856a00120b6c02b03220982002c00502fd02a615382b5004600040c3816d19522cf46508c4508f60eec3af86e30e161bb433f86e90eaa02a46528653004e0ef41a881c301ae366c297854b058616642e983ed0872051444041c3919623840c1814519c616c41f640a9804e02a20b6c2a7056a31140e185df0046000415981e3152a327c1dd827f0b32006c14f8b8104de05b214fcc9f188a177c5fa829f184109fe1b48c9e83c70a9c15a8c450386177c01180010566078c59c89e904fe0aec00d859906d10aee59c8c450bbe2fd458e829f84d60a7a151c3bd01e109fe1dd85df054605b458041e3854e30ec00082a7056a31140e185df06d216640f18023054e0ad41598a530035078e0e182a7056a311400083bb004e11fc1a386e70e96177c1b4822d08be078c15382b5188a00041dd802708fe0d1c37286570386177c116845d0dc6194c253851707020dac5508c3c83c7129426741c3854e30e20c3c2a7056a31140118001056617fc0c382bb192a0ee40e1418780460ad42ff82a7188a000415981e3194e177c0c3899f077632720f1c2a7056a311401185ff00020acc1dc85e10387267c0c3c3cd07060f9c1f483e1136626bc41d8187134502a606f87a3072634ac2e983ef1eb100e6370872303c61abc692816717e614cc06e8203077600bc19a80a905f612c439c80390596123475040398072017c32840a98afe0c8c09480dd040600bc19a86c50d921b0c35d877103861d4c55b8df10152123428c84ad04fe14021a8c3cf1d3a328a1a2c6cd1a490ca63578d24863709bc257805d1af238f46f9430984d60bd403281ee80ff31ac5958b730672017425787510cfe19cc081800d009601fa166c92b04c2009c59542cb8d221ddc6f842a3960209bc59e42a18c1a0f4214bca330635091e66a8c2b05422e3a0b6c16d08be1df210dc1910056037429982f51a620422040c85103a63362011c0230102060c15382b50566086c420900303f5086e04082b31505020624382a7056a0acc14b82a30436008c061837f0102091c2768c1d013e003c458823702a63fc477987948587196c7d442a3856a0b2c0114297908209e415a82c301310a1632585fa84bb0dfc27640f587ee3e141cf409b88f603d2000c2b30002026c5e042479b7a13ac2e5416588fa14cc07ac5e1076a08b204dc09b056a0acc0118a0f03f5026e0118841090e0a9c159837f04022a0c15180810d4e13bc60e800f176a2e8c5ab823704d2171c123400584e62cfa000c2b505662f0c23f809b050a177c0b28005005a00046b984d48003059415a82b317860a142ef80f5000a05b41d7802d00020d4c04d847f1d4a0d1425584b10dc61bb437486e50ca619ac3aa86570ab209745d48baf161612941b982cc84bb0ad415980771dca233a0b6c47f0aba377c51d4005856600145ab416585662eda07ac2b505662f0c1538533178a117c04d82b505662f0c23f82850bbe0a9c002853316b203d426b4001800a0ad41598bc3050a177c04d847f054e000422f853309ae2d645e280f58e9e00b476140018566001415a8bc3050a177c04d847f000215743b587670dd61d2c26b84af16be28ec5ef400185660ad45e184c9050a177c0028001081e0ed40da85ff16ba223a000c2b317720acc5db82b505662f0c14285df013612bc000802d1d49000615a82b3178611fc14285df013612bc26b87490dde2f2c00282a716b200045b1400582ca103c07a82b505662f0c14285df013611fc1538005052e05b452583290e9e2f1437589fd161d05b65068ba5175600045d3400580660a9c15a827302fe180c48884671b3a) (q (ReplayFast.packedGroup 6 0x84e13c82131da60df416f421394c60b7c540821309de00dc221843f087a0df404e89b9136a1e341dd8f4714210b7e10984ef013232f416f878c84270dfc01f837f073a026452e837b088610fc21e8ed3122626e43c68dc904250e761008bf4873300b46bd43938886110447b438b9aea39b476c43738ad60d9e6678eee83cf00040f3436192da1b4c4cd435583f2258c7aa80a901de0082183c1cd0b860c1a141c4cd0f09002e1418d61001501e60ef807908ea363c26340f185da3bba035c06b01e10a8e03582a286a301ac804417980d605e2028c06b00a105560358154868b01ac209433b80d6105a164c06b059108be035822e818301ac060433780d61c1a198c06b0939043e035810e865301ac42f432780d6299218fc06b063d0c76035871a863701ac2e842f980d60be2188c06b14250c3e03583d2861b01ac6d5418180d60602077c06b01dd0c260358ffa860f01ac1b0430180d6111217ec06b19b50bee035887085ef01ac4e342ef80d61c4a170c06b1a350b360358aa8859701ac6c642c580d634a2119c06b04650aee03588be857301ac1e242b380d62a7a155c06b0d950a7e0358628851b01ac2e0427f80d6150a130c06b08a9092e0358448848f01ac223423b80d60aaa0edc06b03b5075603581d4839b01ac0e6421b80d6345210cc06b05c1084e187895b060e25ea0fdc1731aad07ae149854f01f602a20cec42103d21e3c6ae819c83c7272c7f441d3800229ea091c243011e099c091884117ea04dc6248bb318a62c9c5fe8c5718aa303c24983bb064d06f6415804f118d066e25d8201007e13c2074c06b01d106566db8930831b159c2b98474831701ac0fb89c482ff22cc730416d86fe00fc74b409b848616bc04d414f91de311a0a3c3e5074104de00081bc82134034469410789ca0dc207ad017120d03ce12782fd03a2092a057c001188d02a600082b8813701ac0fd824281031424704407f80d617d4383406b8002295202bc57f0b4100e601d802908fa124c057401b81ba040a005c6451e2900161dd8483150d0006054814f0a6600e4000806b004e006c02b847f0bbe01fc145800b000a09840c181c31825002e2ef847f0a6609ac17a84b11a4a086435887490eca1a7c268855903de127c0058fb0800b0014000814f015214cc01c80570bbe0a2c60940058002053c1d983a700d602a4299803900ae177c03f828b14c2006c15382b50566070c5fa800504e605fc1bf81fb03f205cc73887931dee11940208e5d016608fc509819b09b2302a03fcc710072053c02b85df015214cc145800080af053c054800100ae01fc6928a1b0d6901fe054814f0a6600e4000828b06221b8202bc023056a1f0c00d80a9029e14cc1018001056633a403f8d250d6a1acc02b828d01e6020404d806d13e633542558491066e118a04dc00100d6009c05480dd0406008c66c83390cba00f466a408185660ad401180f3029e000414680a900fe349435a86f700d6002c66a849115423ec425583551d62336202bc001029e02a400d807f1a4a1abc01182b50f8600e402b806a80ff00e4054802305e60bd40028c3480af00cc03d8533004e037433c8765021215740c18319038630d40408d1f1bfd006e054814f0a6600e4000806b004e03741018023056a1f0c02b807f0322026c674801b0436042461a86790ca6335419b803d09222a8450e873906d60d546918cd88037008c02b8001015201ac01c814f056a1f0c04d82a7056633543e1807f01360a3407980f519d2009c06e8203066e08ec1e7801a81eb0cc402e83dd19b1006e1d380f3051a33546748a610322009c4b280f500360fb40a28c01020632e433c83810ca6333207acce919aa124401e833714c2166417285b10b562b5467180f5022e33640c681eb00ba303432e87470329026e03f819101ba0eec465407f8a66009c06e8b9f17320eec04d88cb068e0a2c0c586e30bb61a2c19440578072053c2ef8023056a1f0c05480010566015c03f819104de05b418e831b125633742608c3307ba335a03fc5df0a660a2c5cb40578072053c2ef8023056a1f0c054853300d60004159807f00ae0a2c5b5843b020e214417a8b91074e0ee409b8345172a060c7a7410796d610ec0e940578bbe009c06e819104de1ed40b6831d12560e9c1dc8c2f1862015c18d8c2c80af14cc10183f7048e015c1e78fff073a0074238836680af124419b823b1d3a015c378873b06cd01fe01c814f0bbe008c15a87c301520004159810702da01fc8008a5080ff041c01c814f0bbe02a40008191125609bc035802701ba080c03f41078072053c01182b50f8602a4000806b0566041c1dd8b72820f177c299802701ba080c13081070aba08b45ae81470eca1d9c5038a050d5e1d2c5f98d2505ee0c340f18b9307ba2e4419c84af01b61ce428d8779091e124c55241e38e1614cc101833b07263a6c1f78a51172212bc06d87390a361de4249861283b32b3c6de8434829f008c15a8c93029e00e403580010152037415a82b318ea120408a8c8d03b2232c1d382890e6a1b8c68b82131902078c60f8bf516fa09bc162421394fe0f740788c1f148a2df20ecc2b518ea053c01c806b015200040c1819116fa00cc5fa8095183e01b413f414f856a053c53f81fa829f008c15a87c30072000405480dd054e0acc0ec8c75022a) (ReplayFast.packedGroup 6 0x2440fb81191b6a000480f4045808a081403380810356000405b880d0102019c0d081a700de000402281610bda17cc05c80bd1a9e0b2c12140b980ce17cc2f68081023210b4000856d09c2136c1f6852905ed02de0408119000202dc2b68ff2816f019c02280010102046405b81a1034e01bc60e80b91a9e091c12140b982c200040408119017a02de53d8ff28103019c21680a905e20a242078e7680cf17fc04080b700de02e40b08f35036a00cc05480670c96290413f40b99c8228dc0da40b78bfe020402281611e9a098c05b40818bfe02040008161017102de66780f101790206037804502c2192c3a18f350a5a138431d8035002e0dec66785fb19fe340c1838d0b04562252037c06f018207dc0408045040e3cd40bf816f021a06c2037c081016e01bc2ff40b7818207dc04081731c82095c3a181b11486375a037c0f700de020479a406f81820004022806f051e088c0eb80b70a9903de06081f7010212ec13b8d948183020479a8081018203dc44f8d4081ef020400082530182192c3a180450ada08d4037822505f60fb2060c001010205842ff80b9999e1cfc05e4081808a08140b080810172000402280c1109e0a4411280f70c02192c1b8830f1ab503de0228161041a0204060884f05220894685822104460a3c21581a712c60c7c12d82f70c961fac1c040c1806629041438bf51ba63c8c14740b9885617dc6d284fe813f058401f4045800201148108252808b0004022902301720474060809f06e1030605c811d013e00040228a7b101a3f7462940b9800201140b081b51a8e02a47fc842d01ee02e4060830314f601a2060cbed013e17cc7e18013028602f205cc56d06e20fb426d84e10f91011601980010089019e0b48fc303b901160b08017008a058405488410bfe22947918bf5034606a41788067051e08cc09b815c80cf21042ff816103ae08bc4148252808b058409081d10392075c01980c1008a02a40d8829d045e02e46e986310245011603381ab12c6333c0228e22818300cc0908067039207440b0813d03560444154898b199e02e4060413d85ca0b8c09081c903a202a40d8842b085a37ba090c033027a00040c5819f028204840d5842d01520fb41698eee824305046678f4d02423bbc1f6418b826a062a09ec13d033f0c4442085fe82c30dfc0fc8051011e022c04280d102c23ca40cf8fbb019e05d410985ff0152333c7e183510e7a2102109c0370ad615d47818fb9039f1e6475188ba833f0004028819f05c207e40b080d10592048401b837307d9058602880850116034418889d1085a06ac0d1808f06fe084c1aa80a902c200646ea8201117a073a109c4f3006e3b8a0b0c051035610b4042808b01a20c444e884f3034600dc1aa80a90032375450f83ec82ab000c09783230e5e1cac38b866102c23bd20a1c5b31432162c6fb40e982860d12001c00314d101ae25c825d1dd5000e0018a6f14c603a4035847d1696194c3718edd056e2842035c0e905461bcc32986ff0dc601ac15b8a2e80d703a41df8443087e00bc76e834308ae0edc1ab815515ce01ac57a4193807e0cea001c00303262a2415780e88007000c1d483b1043a064e0c98212843b28440aa80e900620ac4549400380061b8c32982a2800710fc2208193071e0e340018459068d064e38686f10545055621f843d134a064c0aa89ff01d2110c220843d043a26844cb837d131a242c16e854107860fe421c80eb07b20734547850e85bb10f422089a107ca20e4548893901d2153c30383c707c6266c35489ac843b10f40aa8888832705544ff843d111208740c98a74843b0b7c508415585be06d467880e902aa17d41ac4155887e10f44d28cf106f6103c0c183a513fe03a42a7860f0c1610f42158155135626bc16e8ae9043a11f459d42dd93fe0e940168443088212046bd84cd16761b8c57e82dd15ad0556215842919e20dec207818305be27fc1d2802d0886110421e83f702aa12046bd8d750dc6099c3298afd000e0d345118b1915b1055616f83a501d2153c307860b0c0e10f45188ae1147205544df851f13850d661be837b04610b7e15b80e885bb001c5e642a396960e4c4fb42138a76039c7bf4155873a2a8a074c9e501d2298c540821302aa0ed453a415580522a040aa8add072634fc7d4415589060552109c21314f9055616e842481d3298c1bc82a3006300c40d583c902aa03a2151c37915020ee4387839f15020ee4387835905be0a8c51542df877634b41d582df0dc50d6654083b90e1e120c1ac83bb1a5a326c37183bd05bf194c16f435993be289c1ac8392873f084c5408a2315b22b841dd83ab073e2b5a1dcc029005e277a1d5c43f087a0ef41fb89bc873f2f2c37d834886f327fc53183b907562a042418b3b005a084c1e28ae915c20e7c1d383bb076a28c457b80ed07ee3ffc72a842f08620f6c1bc43c589062cec0168d7b0dc61ba4329872716962b5c1e28bf715b90f1621f843d07ee26921dcc02d04262b7c57d89f71af634fc1c943ab950200b4387821315de35ec371865315b20b7e5a58aec8427084c16f89fe84330fec10c42df85be0eac25c83b9090e13b21dcc443087a0dec4cb43ab95020e942418b3b14d90e960008a9c864f0f24130832717a20f641fc81cc85bf0b7c01f439f9f520e7669f8b4a85bf110c21e837d132d)))) (q (q (ReplayFast.packedGroup 6 0x74a088c03706fe203c4028dcf1011043e3b182670715041610c83a282072c9c7138c4880c7039c03140f19c0639946fc40d7867207fa05ac1f103ea1f72059cfd907da24b40af409d8b02125c1eb408f92da241c3fd8045133e0c544c0401b8cfe0414017801b013a0ec461f802f0cfe006c0478105074e040c06b809d077631146208f0313d60f8c2448fd9085603a204ec2af0cfe04141dd800118ad023e1db8104807f006401f406f88420572004cedd0dda19cc0c88df30012232a029c3e9028d0066000803706fe030c04e806f003213bc17e825f008a16a404783ed079e0f64571841900a608f4078408f813a0dfc00c857509dd006604e837f00de121410080b3077e0f9c1f082750e32392c7b88f81196a02d4102864f053e165c087823705aa0064088808f0b9a0bba088c37f013a02cc03783cb0245043e1bf82750e32000405983e11c960f9c04e8f710c9e0a7c2cb81391eb636ec00082af1c660b5a059c09d06fe00dc19b85ef0bd202cc4c28ee303be00542c840b3813a0dfc19b84df0bde121401b846d0a7a15842a080b307da01a409d81c7027d027604e848704020dfc087871904f2354c46e8eab0222044c52b883d033d044604e848704020dfc087871904f2354c46e81a11d56392c0d58d99027a04420d5c42f103e20520d0c3e3013a043c1bf84871f0213a425b8eab0e32080432781cd04f2354c1f083d911ba2aac2068d99033d062e01b8816821f09d404ec37f09de043c04e83e70002080401b81419f0e3fca087c00106fe043c277800506cd043e08781b280a732fc5a18cbb00a632da087c37f09de00040ce81411f86001401b8c1d0402121c1058f8b1a1612e47c38d43008a062c3d58e7901520a945a9810e82830dfc2778001000a03c624388411ee606d4078410f87da05040348def021d067e20d8110833b333c0028302827f04fc26e418f894a1dbc199860d0b3d062e01b82cf1e8d05fe05080a30ca905e63a28e53050105d600f81c11ae103e66cd83a101f102ee05d8f7902ae163c05280cb0cea1cc436d8f11144a23f20b9c26f07f9053e1bf809902e6227c000803306fe35dc73a814e82e701142438a97159a056473a8001029f01140a740b786fe02da0b8c63d1115012609f8048807308fc01c416f83a2071208ec08f023905a61df8168810709ac041416983ae05e20b0c42101d1057655a878f037e1a1c396414d863207a421084cd050618247874149848a06720a1c82b0da620e209ec5fd1bc104ce022881301d1048e40981b501d104761bf811c81eb2a84638407f98aa2c9c6248c4d095e2732039c5090a0a141c7b48f5280df0f1c03f406b808a03a2002c00509be139c2fc806b026600dc18e83ec80d700fc002c04500e617d400283e7026602f2002c5f500de01ac5c68b8b0ba62e140028b870a620ebc23d822d16050016035806f170a01cc2f985f5000a03d405e400597062e3430c8589064e0e845d98b7f005e001207ac06f00d62e0c10088a102a501ae0398fc30bea026404e87ab00d6366c1d183fb07b60b82035c5f5013202740398c1d1cf210c4243803300d621f2037c5f500e617cc0378589008a02f409980f506c20cf41ec830881eb04cc2f68431006e17cc3f98cf7002a0df41938ac5006a401a037c045024617d430c85f30ba604f4193806f196632b44008cab0a6200b4161406f8be617d4091861907ce04f419380fb07be01cc207806f01ea0fac0a188551216063c226872f0d02053440e414381d201f43fa87f90f8a1fdc09587a080df01ec2fa820100de16f4134852318460ebc612413d8bea16642e98bb3027a0644074413d99660da4655412380e617d405e8133006e0fb2039c4e100e634746ad828d0936024a039c37f0bea17b457980450132136c0918509188e2dbc0748153032201cc1568bb2824714bc2fa85f30ba609845938c4918ae313c01483af058501be022813300dd01ae019806a8243019c09b411f89da0e0425c8f40823b0114277411b865a08c2088c15318c1043e6d680a8821b08cc0ba810e81ef1a8c55040f1823603a644486d310f102d61008e0681670dfc05a80b303b503061148f1081731ecc2d240b7808a026204bcd231b8101be42a890711f23afc485406783be08da022c06f00ce01140c182b7056a402c743856b0aea0abc7db8f67023e003c008801307da3fe4738833b0be217ac7818d33058a276c04b406f80ce01140b0806f0bea17a415b81b500660a1c2ba81fb00020abc775878d0bea28dc05b81cf18a206ec626895d189d000e0018740813f000c348409180060c8203cc0030cc101be022856b00f2019c0378ff280f301e40008161202501e603c8f67008901e6037804500f215ac000880d00ce3fca03cc16100ce02445208079142a391c72b4079808a15cc0b080671482285404885f10bd60734125842b00de359c5fa8e411bba131c03c862703c603a2048c09f012102de5208f02813f011424485670a1d025e437826c812305843cf838080df3d2c033804500de103c0fb82b71572047c6f281711f6e09044ed86c701031d6c485406f85d600cc0b08067202a07dc4788045142a17ac2f88d77012e01b4244856700f2090a033c0670002094a033c09f008a05840fb81191b6a019c0a4827b023e379452884890ace1e7c13289e680cf) (q (ReplayFast.packedGroup 6 0x1f40684023808a00fc04c80470242008c5b7400580460012023c045007e003c264890d10aa011c08181e917c603f4243811e808f011402383eb018a00fc00788550046046c628841f011d031601f890a808f00fc485803f011e00fc007890d008a21540f284c90c0a18443218143004603fc20f8175025203140238adb0655011e022803f10aa062401f8046825306640df844a824f00fc02440579d1e1cbc3b886bb0c7e04a4332805703d639ca05ac4cd004101c61fb8a8b030a11c41ed853713e601c418d82cd058d005600a80b48177005405d411f802a047a08dc0150235042600a8108824b00547354123802a126200bc015002d032e00a80ca817b005405e4121802a263208ec0151ef1045e00a8bf48227005475a4111802a2822087c0150ffd025600a80948133005404c4107802a1f6a082c0150fbd040e00a87dc820300543ec40fd802a1f5a079c0150fc103be00a87fc81db00543fb40d3802a1f92068c0150fd1033e00a83808187193434c40b980ba3abc0c184af0dc61b9c377874b06ba10dc52340b7866a35241cc408b81fe01aa043c087001e0dc2043c00f0f3a376a042c08b016e021c0078ddb073614140b6823b008a0dfc75a889f0c9602142b284310412081c34c8541200d022e08380b6810f003c3258de9008a0dfc75a8087001e227c0904087801e0dfc03d8085081e192c6f4837b11a610743e94085801e15c203fc1351ef501d60078e9680d30aac1e3858680cf003c6ed4051801e09ea024c00f09dd010608080fd02fd00e621c813d18a100c65b78c49005a00e2007c37b06fe00fc00780310326008c04985290a56121c159849b029e01042e984db046a01146ad84310b9e09840a98b7118be319c7968c5880830dfc0c98023090e0acc30f814f047a024c77c84f109720104024836115560c9c7f540498936187c1f083e70852165c7858ee1044e05f472b40418a2e10bc1e48040806300fc0078023029e121c11e852b0a52024c28b8049002200c40cd805113320f9c1f4814080a300fc0118487012614a42958049029e00c4566815909e2149c7068cb5072e065c09e83bf07820b02018c52b0a5208d402282bb06c2106446782d91bfa03b4018816e809312e403a8e81158a13c4693801d046a0be2008cc8918de2ccc0148c7b13e231ba007c03f090e053c10a9019001e0044009803f0046024c562852b0a52008c02482b30c3e126c180821b00ce0b1423884bb0f621a3c0a040498266008c77c8acd033613c40ac823704720c043d881a505a2074434781af060a3c5c7f9886b09e9010652c80399896314c4f88c48806f0494093865c8063185c1ec830c804320847af401980520d1a00ac001006e0144042800100a2174c00a801906fa0084133827b1a4601fa010c01900a2067400a80390bfe1f0c1be8211041e022c02080370186034406980871ad600c405480ef004201241f6842706c601a409b810280d3014402085d303020bcc6238c551892303c0c38c4c80930f8402484f3086201a415c4015811601440898015008200dc00c85ff01e6109c05c821508ca033c06981c31d3239e40bd8329026e205a05cc37d0116014400c8113017103ce02080510116044c00c85ff06fa3f2430a80f3017300cc05c40f3808210c41be808b042a119c23480cf01a2034c73c87ab1ab2041480340cf81160144089801906fa02e6406824c80d30fec034409b8002090a045c01901161f0c000823d0186040a045c001006e0144042c5750ad60fb41e7832a80a301441028039031602140288041006e0dfc045809b01722644419887f0f1e1cbc35d80cf128e093c0798d8905260a6c10b82bd1269033e6c281490dad02e606780850172370a067c09b00a2022c020837f0f82384c12785c90422363a05cc09b01160dfc0208051082a27543e08e6d0109026e04d8085008202e401c8e671ad902e604d803912ed026e04d84a5008200dc355808501723a3c19f8e8d0ef6177415040b9806e1aac1be81111cf63c1c3c484fb1059026e0428041006e1294355809b1ada1e241508834813700dc7e787691cf5022e0428041006e0dfc045864300721aac04d82ff1ada1b6c3ae8e670ed2063c29081710bba208a04dc643006e1aac7e78dfb0e5e1cc43b8875d12ee129405c860d065d022e01c808506fe0104045809b12ea3c1c3b488a2813726443b489d2811700dc1bf880f10863c1c4194085807225cc0208085011600dc3558f950db61d741be862b11a5022e1028050810b0dfc4d5405186fe01446ba801900820c4c6324051810a0144020837f01d205342108fb312e90216020808501161b4c441408586fe02144c8408b808200dc355805106fe1ee422987370dbe28fc1bf837d12f63b641c44051922201040288854810b0dfc486808506fe26c2042c31502c2370a028c4211e0a23e2023d0111215010602888c500020dfc08e804518aa35d43698ed911f100e60898039118a026a01cc0410272048c089803900a2021406881f9021e011c4b1808a808f011c1c888ee8117044c091810f00a2022c06883e703f2390c79380ef019e045c477410f86fe043a09cc00118a9048e089809b87ce04f421c800118a101060898ce08073044c2cc837f018604dc04d804109de00e2020c37f008100e66478b35180600e463941138032) (ReplayFast.packedGroup 6 0x5c01d403780260abc1b08279027209cc019801704ce00dc01dc2b518a204c45d9403780da103c217806b012a0fbc1fb818301aa00ec020803705ea010a01dc03b1825010e00389548083010c61d4037806e00ec02082f5008730fc1d88bb080830d4c03d80388077305c1d88ba28073254c06980f10ab625346d2891c806f304c52f8bb7187631b442384b105ea14ec031829713de1ad435886450cfa1c4434f8271072a07bc030805f15b63f5a018cbb7174612041a08d351495007e0038439086203ac2f580cf0222044c803801f13d6150428782f680470abc6de40138026005c1b0828900a602a2009c361002e0a240548001040a0e841f18036801f001c0678c6906d603d2003c0010022024c00980070046003c0188f3d00ce04546268c4916de31546298c4b06561b4c32684af1982124407687bb135a26bc05b8551137500de00c8816806301d4011896700320f941f48e1707423e8c1b040198022050c6f386d301d9004e1bd80010026348c00380508027008c00c801307d200e2009c023012601cc46b8013006e00c408a4039964e3e6408e804f03f900c669180190c2a192c018840f010100c6003800f0a2e102401840379a460064003800f0a2e0fdc17c864b192e140a009c013003a0d9410a40198032003c00386c680330dec69140078002024c10b8037074e003c28b8b27189231546298c4b0902006437186e71a2e194c3a5814f04e6099c6078c4709a612c400380db03760abc62b4037806e02140118b27007231440d681430da6042201cc0370046103c42c81431bce048a01bc037052a36cc01d8085007100ee011807f03ee08cc049403795963704139814e8047008c102814e804700040114031827a140a011c23d0a2e00c2010c06d0129001e258824903de02b40038708803f142c2634011802200ac011802112ee00dc4b9801f01a20d840f9857d010e113c4bc403780220fa4015402387ca25ba010c01107d600aa008c01f06f625ac4b980210e5600440a1802312ee00dc48f800101fe065201bcd5f1312085c00080928047007c1bd896b00421cac6af80c5123e262410b82ed0125008606889731e2201e2008c145047a007c1bd896b01a225cc3d687af07d20fac1f2836112ee25bc31f8f110afa38a4397872b0e621c5c6af86751c8a0094008891f1c6e262402d803b025a1952008c3eb12ee0f944b780d112e63c441f4801f047a0dec4b580a70a2e07cc28480bd00ce01d40d6858d002224c42178d05012e055200fc0cf0046007c1f5897707ca25bc2be83e912e603444ba864303e6114c3958037123e25e47e881ad0b3a008428c8ed9012223e472c893e8047010400f83eb12ee25d40688973008e03a410288f9004601f40604041803e0fac4bb83e906c225d40688973118e12944a280991fa1007e0158037123e010c4bb82e901a2050c4b989750c8607cc22987310cea00ac39b804312ee007c0df80cd0096032c02c8025008225bc39786bb0e2e1cac11e80370f5a1ebc49885831c363bd4072865d0d3606e4085853b019e0dac02a4043828601044b7812b12e603444ba864303e6114c39886750e561c1439786bb0e2e1a04015823d006e3a5403789311dfe054415f8fc500760274021804d01ba391406b8e0280df00ac01b891f0396033a020c02b028600dc48f8973019e397c0e5821712623bfc1f18976804708f447c897312ea190c06887ad0f5e05141f5897700de25e402380e900fa0fa41b0841f00460104094404792e603441f281f7023225bc173893b0afa24c4397812f0e2e0f541c18a3512e20e14023406f87d625dc068897303e61eb4266806f01d20f940fb811912de0b9c49d857d07121814498872f0e6213dc27c812f0e2e1d741eb83d51c020fa401e84a306c20e1c286402b811e050c068897303e600ac4b587910cea1cc4747807992ee03444b981f31dfa1ef4226897512f2103c061828507ce170c208402b92e603440a1837b12ea023c0f98efd1eae1cbc0e08786803f033c01b891f06d6072c11e814307c625bc09580d112e607cc4ba8efd0e5e1c5c39586850cee1afc01b87ad0f5e24c477a8e1b0b06027c02180a30142042c073853b07ce0d8402a814b0192007c01583ad01160ecc32c80b512f101564b989750c861eb43d780d1009a1974006811b0d6a1be44bc8299069e1254048403792ea03444b987ad0f5e01540a184fd014a0c940f98efd1eae38bc5f18e3500461cac39b804b009a357c6be87450962016c01b816b023e3a9a01bc09f00f2087c01b869a823f029408f405592ea13f406880a512e6190c0f987ad0f5e051477e8f571c5e2f8c71a80230e5638c423c8d5f0d8235f43a284930076015208fc16702c605e202ac4b100b6009402a86550cc6199c68b8739010605dc0f7409981a23c44398875d118e174c3d687af12ea12941978521128a13dc27c85570aa61a4c69e86eb04ce01140748099083e01f4687873516e5046e022856b0c920f9c0028fc8818715842b480c281f3367c07c40c3801e030a07fce5b01fd0456007852c81ff003c6f440fd838e05a2062c00f104902f6007889e811f06f4068406b9f060762024c4810229011e1f4836080473d447b14005800a049c2ba8005001e0f9c05e4005807e01240238045007e0264002802300d60d8420f8dcd16ee))) (q (ReplayFast.packedGroup 5 0x3b2409c80590dc61b9c329800d165a2cc4248834b075e0f3c59b83ed003e01a2006c01b06ea0dac1b080051d9204e40148aa118b631e45ba8083075e305463e80770912007c03480b280070014764801702720f240db8003001a016437180550ca62cbc5508c76801b31ac5958b7318d212bc02e80f6800706dc0028ec907920ab400b81390086016c52f8c6b16562dcc6348c3b095e009402e8491007a0db41b7820300be19b43a48ab31d5e34ec26b80c70306146c2e9843307de16d4381865f001a1a4c07180e10a7214d4001405f840600f424886530e72056c74e852f18da0f3c68c405b8792005c002813900b201540008c4c80b30e6439a8afe80ab001409c84af055a005c02186e30ca600b457f8b6d16ea080c2488e9d0e720f3c29785330a760adc68c8b9c805b1bb4339802d0171014e08d80431fe5014627e86ad009f393c3a2404d806a144c05f8e5f03aa0ae4128404b976609ec09c8c4716de064400e40498086001a017c04f005d011e7f180a880870004002880d022e2da200ecbb3186e037462480231dce0074437404187ce0d8200ec3c701fa15047ec83e313d6259407c801d04ca0aaa01dcb2718a631246288c37188e059462b4007800e243201cc00703c100de00381248067001c17f4031800e20fa017c00701dd00ae00389268043001c4d5401f800e033c02280210056007c2358537006200ba010c033004100be2fa86c704f600ba018c02b0bd6355c426402f826e026c456401f891201142f8801f049611d41af80aa805717c42f581df0aea06340228007204e033a00fc00706ea033a009c013006609cc022811302f6079a009c2050025006e00380ce8027007c05782790272004c1d38273002e099c00d8bc30bbe00c200dc01f006e02bc13c813900260e9c13982670076010c60f8c75096200bc5018041000e00bc1d383490dc61bbc3768c1f0962006c640806506b60dac067401b881e00cc03d835300da39fc0108e75030600e400d830b028a00aa020c4810081010e0008c4904f204e405785df04ce1df422f828a807704e401d845f0962304c60f8c19005e3ef201dc0b102720e9c01d8c75090200bc020cd37069100ee09c877d054e312201bc01f002e02a2011cc51188e2ecc61b8c4901ba012200fc013056a122413c80170ade04e47ec83c7188e2ecc6288c4f1892037c024401384e609e400b82670272007c2e98013176a3044258877f18b1004e1398013003e008c0228152803f001c009803b006e0abc2448273006609e400f80891f06068c0d480cf085e03646d282af0b5e16b42d482db091208142b1810d0a1e0cc201dc01306c2) (q (ReplayFast.packedGroup 4 0x5e0098025000d004e0018017023600fc00083e7002608441f1801b008e0abc025401b8082005e0008205164e005c00d400997663fac62984791892002462340178002051401f8c5518a611e46298b2700221b4c6258c49007a005c6b7401b83da004400d8032801709f4005402b84fa02ea007c037001d00a612c800e80431e5c007401f844a003a00dc9670da6043c36c802f0061005e01084a51359002e02188ad07d20124021801b008a2154007801f05d6029400b88fd1c9e002a00fc10102063afc083401b8092010c007801b003e04641f581f705ce0fa417580290202040c0828fa1020d00a600b8973002a1c7c48c891711da24542aa8a2c804b240c082871f1231007e021801b0092003c1f482eb003e04143ea89191bf21ccc028401f8022010c42a800f0092006c1f4836105d628f436a8d5f062e13f46e5804f0205006e02188ac802f263c028400f80560044079871f124900361f383e10086242c07d803902863f1448440038002000c15b82ad0075000e1e48017000a04e4021800318e22de42408059005a31fc0388361190a0ebc15b8c90800700141e48ec9055a005c01a81390006006c71d807106ea0ddc166800d16562dcc0078c59004a1bcc0418c1314a202347fa8acf009a069c0a9400d80360dd41b58361000a) (ReplayFast.packedGroup 3 0x880430012001c00080031f2a1b6400240038006259a000c3eb0002000c00c89668013004c00a40078026001a002c01302ad000e0098005047a002c1758243003e000c6d98029001d0016000801700120abc00d820d000600340108013000a000c021813904aa0f1c011400d802600145d98b27004e010c0158139188e30dc0b981910ce2011400e8c0e8013006c00180090042010c00b800c8013004c021800502720024015401b964e08f42cc8c531eee312200bc01300a5003600981fd02ae07b4002801704aa24a4006840f015211cc14980570cca23f435c86d50065))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21976 : (runProg 6 (evenMask 217) (s21976,get4 s21976 0) p21976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h82 h88 h90 h94 h96 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4904,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z6048 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2338,(R (R (R Z7311 u24 24) u88 88) u99 99),Z2338,Z2338⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z270 u38 38),(R Z5146 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z6399 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨Z477,(R Z5371 u96 96),Z477,Z477⟩,⟨(R Z1496 u94 94),(R Z6718 u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2829,Z3668⟩,⟨⟨Z669,(R Z5736 u96 96),Z669,Z669⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6968 u116 116),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R u63 Z3035 63),Z3875⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4962 u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z948,(R Z6134 u99 99),Z948,Z948⟩,⟨Z2364,(R Z7420 u116 116),Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z302 15),(R Z5189 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1267 90),(R (R Z6458 u28 28) u99 99),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2656,(R Z7595 u98 98),Z2656,Z2656⟩,Z3522⟩,⟨⟨(R u90 Z504 90),(R Z5461 u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6791 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2882 u24 24) u40 40),Z3737⟩,⟨⟨Z704,(R (R (R Z5803 u38 38) u102 102) u112 112),Z704,Z704⟩,⟨Z2133,(R (R Z7054 u24 24) u88 88),Z2133,Z2133⟩,(R (R Z3094 u28 28) u44 44),(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5052 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z998 82),Z6272,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7497 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨Z349,Z5251,Z349,Z349⟩,⟨(R Z1366 u28 28),(R Z6530 u94 94),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2743 113),(R (R Z7685 u28 28) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩,⟨⟨(R u79 Z557 79),(R Z5655 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6818 u28 28) u68 68) u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2946 113),Z3774⟩,⟨⟨(R u15 Z735 15),(R Z5848 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z2166 108),(R (R Z7093 u24 24) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3152 127),(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5094,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1072 u81 81),(R (R (R Z6362 u24 24) u88 88) u98 98),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u49 Z2520 49),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3327⟩,⟨⟨(R u1 Z420 1),(R Z5308 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1422 90),(R Z6595 u99 99),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2790,(R Z7758 u98 98),Z2790,Z2790⟩,Z3620⟩,⟨⟨Z618,Z5692,Z618,Z618⟩,⟨(R Z1918 u102 102),Z6895,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2992,Z3831⟩,⟨⟨Z758,(R Z5960 u68 68),Z758,Z758⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7131 u98 98),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3196,(R (R Z4804 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4913,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z903 82),Z6098,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2344,(R (R Z7344 u94 94) u99 99),Z2344,Z2344⟩,(R u63 Z3238 63)⟩,⟨⟨Z281,(R (R (R Z5161 u38 38) u102 102) u112 112),Z281,Z281⟩,⟨Z1174,(R Z6411 u98 98),Z1174,Z1174⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3456⟩,⟨⟨(R Z484 u26 26),(R (R Z5384 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,(R Z6730 u68 68),Z1503,Z1503⟩,(R u127 Z2841 127),Z3686⟩,⟨⟨Z679,(R (R Z5747 u96 96) u112 112),Z679,Z679⟩,⟨Z2087,(R Z6978 u28 28),Z2087,Z2087⟩,(R u127 Z3050 127),Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4995,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z6146,Z952,Z952⟩,⟨Z2381,(R Z7436 u94 94),Z2381,Z2381⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z315 15),Z5196,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1317 90),(R Z6472 u28 28),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2671 u36 36),(R Z7630 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3536⟩,⟨⟨(R u15 Z518 15),(R Z5503 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u104 Z2888 104),Z3756⟩,⟨⟨Z712,(R (R Z5810 u38 38) u102 102),Z712,Z712⟩,⟨Z2141,(R Z7073 u99 99),Z2141,Z2141⟩,(R u108 Z3100 108),(R (R Z4479 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z5061,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1045,Z6292,Z1045,Z1045⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z7502 u24 24) u28 28) u88 88) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5261 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R Z6538 u98 98),Z1375,Z1375⟩,⟨Z2753,(R (R Z7695 u94 94) u98 98),Z2753,Z2753⟩,Z3595⟩,⟨⟨Z576,(R Z5661 u96 96),Z576,Z576⟩,⟨(R Z1737 u38 38),(R (R Z6840 u68 68) u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2956 113),Z3810⟩,⟨⟨(R u79 Z744 79),(R Z5853 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z2175 108),(R (R Z7107 u28 28) u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3163 127),Z4756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5126,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1084,(R (R (R Z6367 u24 24) u88 88) u99 99),Z1084,Z1084⟩,⟨(R u113 Z2527 113),(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R (R Z5343 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,Z6623,Z1429,Z1429⟩,⟨(R Z2800 u102 102),(R (R Z7766 u98 98) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3637⟩,⟨⟨(R u15 Z622 15),Z5707,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,(R (R Z6932 u24 24) u88 88),Z1923,Z1923⟩,Z3002,Z3847⟩,⟨⟨(R u15 Z762 15),(R Z5978 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7136 u98 98),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3208,(R (R (R Z4850 u38 38) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4921,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z6115 u24 24) u88 88),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2349,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2349,Z2349⟩,(R u63 Z3245 63)⟩,⟨⟨Z290,Z5172,Z290,Z290⟩,⟨(R Z1180 u88 88),Z6426,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2597 49),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3463⟩,⟨⟨(R u90 Z491 90),(R (R Z5389 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1510,(R (R Z6737 u68 68) u94 94),Z1510,Z1510⟩,(R u127 Z2850 127),Z3704⟩,⟨⟨Z688,(R Z5751 u96 96),Z688,Z688⟩,⟨Z2107,(R Z6993 u98 98),Z2107,Z2107⟩,(R u127 Z3061 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5008 u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z963,Z6163,Z963,Z963⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7449 u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z331 79),Z5207,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1324 90),(R Z6492 u28 28),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2707 49),(R (R (R Z7640 u28 28) u94 94) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3557⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z6800 u24 24) u68 68) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2920 49),Z3761⟩,⟨⟨(R Z720 u94 94),(R (R Z5815 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2145,(R (R Z7082 u24 24) u88 88),Z2145,Z2145⟩,(R u108 Z3116 108),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5069 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1052,Z6346,Z1052,Z1052⟩,⟨(R Z2478 u40 40),(R (R (R Z7508 u24 24) u28 28) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3317⟩,⟨⟨(R u104 Z383 104),(R (R Z5278 u38 38) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1382,(R Z6564 u98 98),Z1382,Z1382⟩,⟨Z2775,(R Z7732 u94 94),Z2775,Z2775⟩,Z3604⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5674 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1789 u36 36),(R (R Z6847 u68 68) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2966,Z3817⟩,⟨⟨(R u79 Z748 79),(R Z5870 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2203,(R Z7117 u28 28),Z2203,Z2203⟩,Z3175,Z4767⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5134 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z6380 u24 24) u88 88),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨(R u65 Z447 65),Z5356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1445 u96 96),Z6670,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2804 u102 102),(R Z7841 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3644⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1996,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1996,Z1996⟩,Z3008,Z3860⟩,⟨⟨(R u15 Z766 15),(R (R Z5992 u68 68) u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2300,Z7162,Z2300,Z2300⟩,Z3215,(R Z4858 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4933 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R Z6124 u28 28),Z922,Z922⟩,⟨Z2355,(R (R Z7407 u24 24) u88 88),Z2355,Z2355⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z297 u102 102),Z5177,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z6450 u28 28) u94 94),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2633 113),(R Z7586 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3500⟩,⟨⟨(R u90 Z497 90),(R Z5414 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1520,(R Z6747 u68 68),Z1520,Z1520⟩,Z2860,Z3721⟩,⟨⟨Z693,(R (R Z5797 u38 38) u102 102),Z693,Z693⟩,⟨Z2121,(R Z6999 u98 98),Z2121,Z2121⟩,Z3071,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5025 u38 38) u102 102) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z967 u81 81),(R (R Z6238 u24 24) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z341 79),Z5235,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z6504 u94 94),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2732 113),(R (R Z7651 u28 28) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6808 u68 68) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2930 49),Z3765⟩,⟨⟨(R u15 Z727 15),(R Z5828 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2155,(R (R Z7087 u24 24) u88 88),Z2155,Z2155⟩,(R u63 Z3128 63),(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5084 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1064,(R (R (R Z6357 u24 24) u88 88) u94 94),Z1064,Z1064⟩,⟨(R u49 Z2511 49),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3321⟩,⟨⟨(R u1 Z408 1),(R (R Z5284 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R Z6579 u99 99),Z1389,Z1389⟩,⟨(R Z2779 u38 38),(R Z7746 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3616⟩,⟨⟨(R u108 Z604 108),(R (R Z5679 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1893 u38 38),Z6888,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2987 u26 26),Z3827⟩,⟨⟨(R u79 Z752 79),(R Z5910 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z2218 108),(R Z7126 u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3188,(R Z4788 u96 96)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5139 u38 38) u96 96) u102 102),Z244,Z244⟩,⟨(R u82 Z1121 82),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u49 Z2542 49),(R (R (R Z7533 u24 24) u88 88) u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨Z455,(R (R (R Z5364 u38 38) u96 96) u102 102),Z455,Z455⟩,⟨Z1470,Z6698,Z1470,Z1470⟩,(R u63 Z2811 63),Z3651⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2029 u99 99),(R (R (R Z6956 u24 24) u88 88) u116 116),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u63 Z3019 63),Z3866⟩,⟨⟨(R u79 Z786 79),(R Z6026 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2327,(R (R Z7293 u24 24) u88 88),Z2327,Z2327⟩,(R Z3225 u94 94),(R (R Z4873 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4909,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z6054 u28 28),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2340,(R (R Z7318 u24 24) u88 88),Z2340,Z2340⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z272 u38 38),(R Z5147 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z6400 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨(R Z480 u26 26),(R Z5372 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1497 u94 94),(R (R Z6719 u28 28) u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z2834 127),Z3670⟩,⟨⟨Z671,(R Z5737 u96 96),Z671,Z671⟩,⟨Z2083,(R (R Z6971 u28 28) u94 94),Z2083,Z2083⟩,(R u63 Z3037 63),Z3878⟩⟩,⟨⟨⟨Z35,Z4965,Z35,Z35⟩,⟨Z949,(R Z6135 u99 99),Z949,Z949⟩,⟨Z2367,(R (R Z7424 u28 28) u98 98),Z2367,Z2367⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z305 15),Z5190,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1268 90),(R (R Z6460 u28 28) u99 99),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2658,(R Z7603 u99 99),Z2658,Z2658⟩,Z3524⟩,⟨⟨Z507,(R Z5462 u96 96),Z507,Z507⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6792 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2883 u24 24) u40 40),Z3741⟩,⟨⟨Z706,(R (R Z5806 u38 38) u102 102),Z706,Z706⟩,⟨Z2134,(R (R Z7068 u24 24) u88 88),Z2134,Z2134⟩,(R (R Z3095 u28 28) u44 44),Z4308⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5055,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6280,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z353,(R Z5254 u112 112),Z353,Z353⟩,⟨Z1367,(R Z6532 u94 94),Z1367,Z1367⟩,⟨(R u113 Z2744 113),(R (R Z7686 u28 28) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3591⟩,⟨⟨Z562,(R Z5656 u96 96),Z562,Z562⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6825 u28 28) u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2952 113),Z3793⟩,⟨⟨(R u15 Z741 15),(R Z5849 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2168,(R (R Z7094 u24 24) u88 88),Z2168,Z2168⟩,(R u127 Z3153 127),(R Z4740 u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5095,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1074 u81 81),(R (R (R Z6363 u24 24) u88 88) u98 98),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨(R u1 Z423 1),(R Z5316 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1423 90),(R Z6598 u99 99),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2792,(R (R Z7763 u98 98) u116 116),Z2792,Z2792⟩,Z3632⟩,⟨⟨(R u15 Z619 15),(R Z5702 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1919 u102 102),(R Z6898 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u90 Z2995 90),Z3832⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7133 u98 98),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3197,(R Z4838 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4914,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z6110,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2345,(R Z7356 u98 98),Z2345,Z2345⟩,(R u63 Z3239 63)⟩,⟨⟨Z284,(R (R Z5162 u38 38) u102 102),Z284,Z284⟩,⟨(R Z1176 u88 88),(R Z6414 u99 99),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2594,(R (R Z7562 u24 24) u88 88),Z2594,Z2594⟩,Z3458⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5386 u38 38) u102 102) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1504,(R Z6733 u68 68),Z1504,Z1504⟩,(R u127 Z2846 127),Z3697⟩,⟨⟨Z683,(R (R Z5748 u96 96) u112 112),Z683,Z683⟩,⟨Z2099,(R (R Z6979 u28 28) u116 116),Z2099,Z2099⟩,(R u127 Z3051 127),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z953,Z6147,Z953,Z953⟩,⟨Z2384,(R (R Z7444 u98 98) u99 99),Z2384,Z2384⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z318 15),(R Z5197 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1318 90),(R Z6478 u28 28),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2700,(R (R (R Z7633 u28 28) u94 94) u98 98),Z2700,Z2700⟩,Z3540⟩,⟨⟨(R u15 Z519 15),(R Z5504 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u104 Z2899 104),Z3758⟩,⟨⟨Z715,(R (R (R Z5811 u38 38) u102 102) u112 112),Z715,Z715⟩,⟨Z2142,Z7074,Z2142,Z2142⟩,(R u108 Z3107 108),(R Z4500 u112 112)⟩⟩,⟨⟨⟨Z146,(R Z5062 u96 96),Z146,Z146⟩,⟨Z1046,Z6298,Z1046,Z1046⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R (R Z7503 u24 24) u28 28) u88 88) u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5264 u96 96) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,(R Z6548 u98 98),Z1376,Z1376⟩,⟨Z2757,(R (R Z7697 u94 94) u99 99),Z2757,Z2757⟩,Z3596⟩,⟨⟨(R Z587 u44 44),(R Z5662 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1786 u36 36),(R (R Z6842 u68 68) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2958 113),Z3813⟩,⟨⟨(R u79 Z745 79),(R Z5863 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 Z2178 108),(R (R Z7108 u28 28) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3164 127),(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5127 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1085,(R (R (R Z6368 u24 24) u88 88) u99 99),Z1085,Z1085⟩,⟨(R u113 Z2530 113),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨(R u65 Z437 65),Z5346,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1434 90),Z6626,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2801,(R (R Z7767 u98 98) u116 116),Z2801,Z2801⟩,Z3639⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1977,(R Z6936 u98 98),Z1977,Z1977⟩,(R u90 Z3004 90),Z3848⟩,⟨⟨(R u15 Z763 15),(R (R Z5982 u28 28) u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7149 u116 116),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3209,(R Z4852 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4925,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z6116 u24 24) u88 88),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2351,(R (R (R Z7401 u24 24) u88 88) u98 98),Z2351,Z2351⟩,(R u63 Z3247 63)⟩,⟨⟨Z294,(R Z5174 u112 112),Z294,Z294⟩,⟨Z1235,Z6435,Z1235,Z1235⟩,⟨(R u49 Z2598 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨Z492,(R Z5393 u112 112),Z492,Z492⟩,⟨Z1514,(R (R Z6738 u68 68) u98 98),Z1514,Z1514⟩,(R u127 Z2852 127),Z3716⟩,⟨⟨Z689,(R Z5752 u96 96),Z689,Z689⟩,⟨Z2108,(R Z6995 u98 98),Z2108,Z2108⟩,(R u127 Z3062 127),Z4124⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5009 u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z964 u81 81),Z6166,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2397 u112 112),(R (R Z7450 u98 98) u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3264⟩,⟨⟨(R u79 Z334 79),(R Z5211 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z6494 u94 94) u98 98),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u49 Z2719 49),(R (R Z7642 u28 28) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3559⟩,⟨⟨(R u79 Z543 79),(R (R Z5604 u96 96) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z6802 u24 24) u68 68) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u49 Z2921 49),Z3762⟩,⟨⟨(R Z721 u94 94),(R (R Z5816 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2146,(R (R (R Z7083 u24 24) u28 28) u88 88),Z2146,Z2146⟩,(R Z3119 u116 116),(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5072,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1053,(R (R Z6350 u24 24) u88 88),Z1053,Z1053⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R (R Z7509 u24 24) u28 28) u88 88) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3318⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1383,(R Z6566 u98 98),Z1383,Z1383⟩,⟨(R Z2776 u38 38),(R (R Z7733 u98 98) u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3613⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R Z5676 u38 38) u102 102) u112 112),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1871,(R Z6873 u68 68),Z1871,Z1871⟩,Z2968,Z3820⟩,⟨⟨(R u79 Z749 79),Z5872,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2204,(R (R Z7118 u94 94) u98 98),Z2204,Z2204⟩,Z3177,(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5135,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1108 82),(R (R Z6386 u24 24) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u113 Z2535 113),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3380⟩,⟨⟨(R u65 Z449 65),(R Z5359 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z6672,Z1447,Z1447⟩,⟨(R Z2805 u102 102),(R Z7850 u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3645⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z6949 u24 24) u88 88) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u90 Z3009 90),Z3861⟩,⟨⟨(R u15 Z767 15),(R (R Z5996 u68 68) u99 99),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2318,(R Z7167 u116 116),Z2318,Z2318⟩,Z3217,(R (R Z4869 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4941 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R Z6126 u94 94),Z934,Z934⟩,⟨Z2358,(R (R (R Z7408 u24 24) u88 88) u116 116),Z2358,Z2358⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z298 u102 102),(R Z5183 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u90 Z1262 90),(R (R Z6454 u28 28) u98 98),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2635 113),(R Z7591 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3505⟩,⟨⟨(R u90 Z499 90),Z5415,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1521 u26 26),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z1521 u26 26),(R Z1521 u26 26)⟩,Z2870,Z3722⟩,⟨⟨Z694,(R (R (R Z5798 u38 38) u102 102) u112 112),Z694,Z694⟩,⟨Z2125,(R Z7000 u98 98),Z2125,Z2125⟩,Z3082,Z4288⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5028 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z969 u81 81),Z6244,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2401,(R (R (R Z7491 u24 24) u88 88) u98 98),Z2401,Z2401⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z343 79),(R Z5236 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z6511 u94 94),Z1341,Z1341⟩,⟨(R u113 Z2733 113),(R (R Z7656 u28 28) u99 99),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),(R Z5647 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6812 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2932 49),Z3767⟩,⟨⟨(R u15 Z728 15),(R Z5833 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2156,(R (R Z7089 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3137 63),(R (R (R Z4605 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5085,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1065,Z1065⟩,⟨(R u49 Z2514 49),(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u1 Z411 1),(R Z5294 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,(R Z6580 u99 99),Z1390,Z1390⟩,⟨Z2781,(R Z7755 u98 98),Z2781,Z2781⟩,Z3617⟩,⟨⟨(R u108 Z607 108),Z5686,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1894 u38 38),(R Z6889 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2989 u26 26),Z3828⟩,⟨⟨(R u79 Z753 79),(R Z5918 u99 99),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z2219 108),(R Z7127 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3190,Z4792⟩⟩,⟨⟨⟨Z247,(R Z5141 u96 96),Z247,Z247⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z6392 u24 24) u88 88) u116 116),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),(R (R (R Z7535 u24 24) u88 88) u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨Z459,(R Z5366 u96 96),Z459,Z459⟩,⟨Z1471,(R Z6703 u116 116),Z1471,Z1471⟩,(R u63 Z2814 63),Z3661⟩,⟨⟨(R u79 Z658 79),(R Z5731 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6957 u24 24) u88 88),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u63 Z3023 63),Z3868⟩,⟨⟨(R u79 Z789 79),(R Z6028 u68 68),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2328,(R (R Z7307 u24 24) u88 88),Z2328,Z2328⟩,(R Z3226 u94 94),(R Z4885 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4910 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z6061 u98 98),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2342,(R (R Z7319 u24 24) u88 88),Z2342,Z2342⟩,(R u63 Z3234 63)⟩,⟨⟨Z275,(R (R Z5158 u38 38) u102 102),Z275,Z275⟩,⟨Z1167,(R Z6402 u28 28),Z1167,Z1167⟩,⟨(R u113 Z2572 113),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3439⟩,⟨⟨(R Z482 u26 26),(R (R Z5382 u38 38) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1499,(R (R Z6721 u68 68) u98 98),Z1499,Z1499⟩,(R u127 Z2837 127),Z3680⟩,⟨⟨Z676,(R Z5740 u96 96),Z676,Z676⟩,⟨Z2084,(R (R Z6972 u28 28) u98 98),Z2084,Z2084⟩,(R u127 Z3045 127),Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4991 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z950,Z6138,Z950,Z950⟩,⟨(R Z2369 u38 38),(R Z7428 u28 28),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z308 15),Z5191,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R Z6462 u28 28),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2665,Z7621,Z2665,Z2665⟩,Z3525⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2884 u24 24) u40 40),Z3745⟩,⟨⟨Z708,(R (R (R Z5807 u38 38) u102 102) u112 112),Z708,Z708⟩,⟨Z2135,Z7069,Z2135,Z2135⟩,(R (R Z3096 u28 28) u44 44),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5057,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R Z6284 u116 116),Z1023,Z1023⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7500 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨Z354,Z5257,Z354,Z354⟩,⟨Z1369,(R (R Z6534 u98 98) u99 99),Z1369,Z1369⟩,⟨(R u113 Z2745 113),(R (R Z7693 u94 94) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3593⟩,⟨⟨Z565,(R (R Z5659 u96 96) u112 112),Z565,Z565⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6829 u68 68) u94 94) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2953 113),Z3794⟩,⟨⟨(R u79 Z742 79),Z5851,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2169,(R Z7097 u98 98),Z2169,Z2169⟩,(R u127 Z3154 127),(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5118 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u113 Z2525 113),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u1 Z424 1),(R Z5323 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1424 90),(R Z6600 u99 99),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2794,(R Z7764 u98 98),Z2794,Z2794⟩,Z3633⟩,⟨⟨(R u15 Z620 15),(R Z5704 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1920 u102 102),Z6900,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2997,Z3842⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7134 u98 98) u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3198,(R (R Z4840 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4917 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z905 82) 90),Z6111,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2347,(R Z7360 u98 98),Z2347,Z2347⟩,(R u63 Z3241 63)⟩,⟨⟨Z285,(R (R Z5163 u38 38) u102 102),Z285,Z285⟩,⟨(R Z1177 u88 88),(R Z6416 u99 99),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2595 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3460⟩,⟨⟨Z486,(R (R Z5387 u38 38) u102 102),Z486,Z486⟩,⟨Z1508,(R (R (R Z6734 u24 24) u68 68) u88 88),Z1508,Z1508⟩,(R u127 Z2847 127),Z3699⟩,⟨⟨Z684,(R (R Z5749 u96 96) u112 112),Z684,Z684⟩,⟨Z2104,(R Z6981 u28 28),Z2104,Z2104⟩,(R u127 Z3056 127),Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5004 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,Z6154,Z960,Z960⟩,⟨Z2393,(R Z7445 u98 98),Z2393,Z2393⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5199 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z6482 u28 28) u116 116),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u49 Z2701 49),(R (R Z7637 u28 28) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3542⟩,⟨⟨(R u15 Z525 15),(R (R Z5589 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R (R Z2907 u88 88) u116 116),Z3759⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5812 u38 38) u102 102) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2143,Z7076,Z2143,Z2143⟩,(R u108 Z3109 108),(R (R (R Z4517 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z152,(R (R Z5064 u38 38) u102 102),Z152,Z152⟩,⟨Z1048,(R Z6302 u28 28),Z1048,Z1048⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z7504 u24 24) u28 28) u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5265 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1377,(R (R Z6558 u98 98) u116 116),Z1377,Z1377⟩,⟨Z2768,(R Z7729 u94 94),Z2768,Z2768⟩,Z3598⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5672 u38 38) u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1787 u36 36),(R (R Z6844 u68 68) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2961,Z3814⟩,⟨⟨(R u79 Z746 79),(R Z5865 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2187 u98 98),(R Z7112 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3165 127),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5129 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1086,(R (R Z6371 u24 24) u88 88),Z1086,Z1086⟩,⟨(R u113 Z2531 113),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨(R u65 Z441 65),(R Z5348 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1435 90),(R Z6663 u116 116),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2802 u102 102),(R Z7768 u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3641⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1989,(R (R Z6946 u24 24) u88 88),Z1989,Z1989⟩,(R u90 Z3006 90),Z3849⟩,⟨⟨(R u15 Z764 15),(R (R Z5988 u68 68) u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u108 Z2291 108) u112 112),Z7159,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3211,(R (R Z4855 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4926 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z6118,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2352,(R (R (R Z7402 u24 24) u88 88) u99 99),Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z295 u102 102),Z5175,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1254,(R Z6438 u116 116),Z1254,Z1254⟩,⟨(R u49 Z2606 49),(R Z7584 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3467⟩,⟨⟨(R u90 Z495 90),(R Z5399 u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1515,(R Z6742 u68 68),Z1515,Z1515⟩,Z2855,Z3718⟩,⟨⟨Z690,(R (R Z5791 u38 38) u102 102),Z690,Z690⟩,⟨Z2109,(R Z6997 u98 98),Z2109,Z2109⟩,(R u127 Z3063 127),Z4208⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5011 u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z965 u81 81),Z6168,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7451 u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z335 79),Z5214,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z6496 u94 94) u98 98),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u113 Z2727 113),(R (R Z7646 u28 28) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3560⟩,⟨⟨(R u79 Z544 79),(R Z5605 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2927 49),Z3763⟩,⟨⟨(R Z722 u94 94),(R Z5819 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2153,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2153,Z2153⟩,Z3124,(R (R Z4540 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5079 u38 38) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1057,(R (R (R Z6354 u24 24) u28 28) u88 88),Z1057,Z1057⟩,⟨(R u49 Z2509 49),(R (R (R Z7510 u24 24) u28 28) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3319⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5282 u38 38) u102 102),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1387,(R Z6568 u98 98),Z1387,Z1387⟩,⟨(R Z2777 u38 38),(R (R Z7739 u98 98) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3614⟩,⟨⟨(R u108 Z595 108),(R (R Z5677 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1887,(R Z6883 u68 68),Z1887,Z1887⟩,Z2977,Z3823⟩,⟨⟨(R u79 Z750 79),Z5890,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2212 u44 44),(R Z7124 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3182,Z4777⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5136,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1109 82),(R (R Z6387 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3395⟩,⟨⟨(R u65 Z450 65),Z5360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z6691 u116 116),Z1452,Z1452⟩,⟨Z2806,(R Z7852 u116 116),Z2806,Z2806⟩,Z3647⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z2006 104),(R (R (R Z6950 u24 24) u88 88) u99 99),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u90 Z3010 90),Z3863⟩,⟨⟨(R u15 Z768 15),(R Z6008 u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2319,Z7169,Z2319,Z2319⟩,Z3220,(R (R Z4870 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4943 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z6130 u98 98),Z940,Z940⟩,⟨Z2360,(R (R Z7409 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z299 u102 102),(R Z5187 u112 112),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u90 Z1264 90),(R (R Z6455 u28 28) u98 98),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7593 u98 98),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3517⟩,⟨⟨(R u90 Z502 90),(R (R Z5445 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1525 u26 26),(R Z6780 u68 68),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R Z2880 u40 40),Z3733⟩,⟨⟨Z695,(R (R Z5799 u38 38) u102 102),Z695,Z695⟩,⟨Z2130,Z7026,Z2130,Z2130⟩,(R Z3092 u44 44),Z4292⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5041,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R Z6256 u98 98),Z970,Z970⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7492 u24 24) u88 88) u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z344 79),(R Z5247 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1362 u28 28),(R Z6512 u94 94),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2738 113),(R Z7677 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3578⟩,⟨⟨(R u79 Z555 79),(R Z5648 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6816 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2940 113),Z3771⟩,⟨⟨(R u15 Z731 15),(R Z5843 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z2163 108),(R (R Z7091 u24 24) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u63 Z3140 63),(R (R (R Z4608 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5086,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u49 Z2515 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u1 Z414 1),Z5297,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z6587 u99 99),Z1392,Z1392⟩,⟨Z2783,(R (R Z7756 u98 98) u116 116),Z2783,Z2783⟩,Z3618⟩,⟨⟨(R u108 Z610 108),Z5688,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1896 u38 38),(R Z6891 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2990 u26 26),Z3829⟩,⟨⟨(R u79 Z754 79),(R Z5958 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z2225 108),(R (R Z7128 u98 98) u99 99),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3194,(R Z4795 u112 112)⟩⟩,⟨⟨⟨Z261,(R (R Z5144 u96 96) u112 112),Z261,Z261⟩,⟨Z1129,(R (R Z6395 u24 24) u88 88),Z1129,Z1129⟩,⟨(R u49 Z2544 49),(R (R (R Z7538 u24 24) u88 88) u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨Z466,(R (R Z5369 u96 96) u112 112),Z466,Z466⟩,⟨(R Z1494 u94 94),(R Z6706 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u63 Z2815 63),Z3663⟩,⟨⟨(R u79 Z659 79),(R (R Z5734 u96 96) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6958 u24 24) u88 88),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u63 Z3024 63),Z3873⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z6040,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2329,(R (R (R Z7308 u24 24) u28 28) u88 88),Z2329,Z2329⟩,(R Z3227 u94 94),(R Z4898 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4912 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z902 82),(R Z6063 u98 98),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2343,(R (R Z7332 u28 28) u94 94),Z2343,Z2343⟩,(R u63 Z3235 63)⟩,⟨⟨Z276,(R (R Z5160 u38 38) u102 102),Z276,Z276⟩,⟨Z1168,(R Z6410 u98 98),Z1168,Z1168⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7556 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3452⟩,⟨⟨(R Z483 u26 26),(R (R Z5383 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1502,(R Z6729 u68 68),Z1502,Z1502⟩,(R u127 Z2840 127),Z3684⟩,⟨⟨Z678,(R Z5742 u96 96),Z678,Z678⟩,⟨Z2086,(R Z6976 u28 28),Z2086,Z2086⟩,(R u127 Z3049 127),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4993 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z951,Z6139,Z951,Z951⟩,⟨Z2380,(R Z7433 u28 28),Z2380,Z2380⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z309 15),Z5192,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z6470 u28 28),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2670 u36 36),Z7628,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3528⟩,⟨⟨(R u15 Z517 15),(R (R Z5478 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z6794 u24 24) u28 28) u68 68) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2885 u24 24) u40 40),Z3746⟩,⟨⟨Z710,(R (R Z5809 u38 38) u102 102),Z710,Z710⟩,⟨Z2136,(R Z7072 u98 98),Z2136,Z2136⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4477 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5060,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z6288,Z1025,Z1025⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R (R Z7501 u24 24) u28 28) u88 88) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨Z364,(R (R (R Z5259 u38 38) u96 96) u102 102),Z364,Z364⟩,⟨Z1371,(R (R Z6536 u98 98) u99 99),Z1371,Z1371⟩,⟨Z2750,(R (R (R Z7694 u94 94) u98 98) u116 116),Z2750,Z2750⟩,Z3594⟩,⟨⟨Z567,(R Z5660 u96 96),Z567,Z567⟩,⟨(R Z1736 u36 36),(R (R Z6837 u68 68) u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2955 113),Z3799⟩,⟨⟨(R u79 Z743 79),Z5852,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 Z2174 108),(R Z7104 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3162 127),(R Z4747 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5123 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R (R (R Z6366 u24 24) u88 88) u99 99),Z1076,Z1076⟩,⟨(R u113 Z2526 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3353⟩,⟨⟨(R u1 Z426 1),(R Z5341 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1428,(R Z6619 u116 116),Z1428,Z1428⟩,⟨Z2797,(R Z7765 u98 98),Z2797,Z2797⟩,Z3635⟩,⟨⟨(R u15 Z621 15),Z5706,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),(R (R Z6918 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u90 Z2998 90),Z3845⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7135 u98 98),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3201,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4918,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z6114 u24 24) u88 88),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2348,(R (R (R Z7399 u24 24) u28 28) u88 88),Z2348,Z2348⟩,(R u63 Z3244 63)⟩,⟨⟨Z287,(R (R Z5164 u38 38) u102 102),Z287,Z287⟩,⟨(R Z1179 u88 88),Z6418,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2596 49),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3462⟩,⟨⟨(R u90 Z488 90),(R (R Z5388 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1509,(R Z6735 u68 68),Z1509,Z1509⟩,(R u127 Z2849 127),Z3703⟩,⟨⟨Z685,(R Z5750 u96 96),Z685,Z685⟩,⟨Z2105,(R (R Z6992 u98 98) u99 99),Z2105,Z2105⟩,(R u127 Z3057 127),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5005 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R Z6159 u116 116),Z961,Z961⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7447 u98 98),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z328 79),(R Z5204 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z6490 u28 28),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u49 Z2706 49),(R (R Z7639 u28 28) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3553⟩,⟨⟨(R u15 Z531 15),Z5597,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1629 u28 28),(R (R (R Z6798 u24 24) u68 68) u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,Z2912,Z3760⟩,⟨⟨Z719,(R (R (R Z5813 u38 38) u102 102) u112 112),Z719,Z719⟩,⟨Z2144,(R Z7079 u116 116),Z2144,Z2144⟩,(R u108 Z3113 108),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z158,Z5066,Z158,Z158⟩,⟨Z1051,(R Z6310 u98 98),Z1051,Z1051⟩,⟨(R Z2477 u44 44),(R (R (R Z7506 u24 24) u28 28) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5267 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R Z6563 u98 98),Z1381,Z1381⟩,⟨(R Z2774 u38 38),(R (R Z7731 u94 94) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3602⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5673 u38 38) u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1788 u36 36),(R (R Z6846 u68 68) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2965,Z3816⟩,⟨⟨(R u79 Z747 79),(R Z5869 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2189,(R Z7114 u28 28),Z2189,Z2189⟩,(R u127 Z3166 127),Z4761⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5131,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,(R (R Z6379 u24 24) u88 88),Z1096,Z1096⟩,⟨(R u113 Z2532 113),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩,⟨⟨(R u65 Z446 65),(R (R Z5354 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1436 90),Z6667,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2803 u102 102),Z7839,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3642⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1990,(R (R (R Z6947 u24 24) u28 28) u88 88),Z1990,Z1990⟩,(R u90 Z3007 90),Z3854⟩,⟨⟨(R u15 Z765 15),(R (R Z5990 u68 68) u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2295,(R Z7160 u116 116),Z2295,Z2295⟩,Z3214,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4928 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z6122 u28 28),Z917,Z917⟩,⟨Z2354,(R (R Z7405 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z296 u102 102),Z5176,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1259 u26 26),Z6446,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z7585 u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨Z496,(R Z5413 u112 112),Z496,Z496⟩,⟨Z1516,(R Z6746 u68 68),Z1516,Z1516⟩,Z2859,Z3719⟩,⟨⟨Z691,(R (R (R Z5792 u38 38) u102 102) u112 112),Z691,Z691⟩,⟨Z2116,(R (R Z6998 u98 98) u116 116),Z2116,Z2116⟩,Z3068,(R Z4212 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5024 u38 38) u102 102),Z88,Z88⟩,⟨(R Z966 u81 81),Z6236,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2399 u102 102),(R (R (R Z7489 u24 24) u28 28) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z340 79),(R Z5218 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z6500 u94 94) u99 99),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u113 Z2731 113),(R (R Z7648 u28 28) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3561⟩,⟨⟨(R u79 Z545 79),(R Z5607 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2929 49),Z3764⟩,⟨⟨(R Z723 u94 94),(R Z5824 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2154,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2154,Z2154⟩,(R u63 Z3127 63),(R Z4544 u96 96)⟩⟩,⟨⟨⟨Z194,Z5081,Z194,Z194⟩,⟨Z1063,(R (R (R Z6356 u24 24) u28 28) u88 88),Z1063,Z1063⟩,⟨(R u49 Z2510 49),(R (R (R Z7511 u24 24) u28 28) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨Z406,(R (R Z5283 u38 38) u102 102),Z406,Z406⟩,⟨Z1388,(R Z6571 u99 99),Z1388,Z1388⟩,⟨(R Z2778 u38 38),(R (R Z7745 u98 98) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3615⟩,⟨⟨(R u108 Z601 108),(R (R Z5678 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1892 u38 38),(R (R Z6887 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2979,Z3826⟩,⟨⟨(R u79 Z751 79),(R (R Z5898 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2214 u44 44),(R (R Z7125 u94 94) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3184,Z4784⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5137,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1112,(R (R Z6388 u24 24) u88 88),Z1112,Z1112⟩,⟨Z2541,(R (R (R Z7531 u24 24) u88 88) u99 99),Z2541,Z2541⟩,Z3399⟩,⟨⟨(R u65 Z452 65),Z5361,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1454,Z6695,Z1454,Z1454⟩,(R u63 Z2808 63),Z3649⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2007 104),(R (R Z6955 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3012,Z3864⟩,⟨⟨(R u79 Z785 79),(R (R Z6019 u68 68) u116 116),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2326,(R Z7171 u116 116),Z2326,Z2326⟩,Z3224,(R (R (R Z4872 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4948 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z6132 u98 98),Z941,Z941⟩,⟨Z2361,(R (R Z7410 u24 24) u88 88),Z2361,Z2361⟩,(R u127 Z3253 127)⟩,⟨⟨Z300,(R Z5188 u112 112),Z300,Z300⟩,⟨(R u90 Z1265 90),(R (R Z6456 u28 28) u98 98),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2652,(R (R Z7594 u98 98) u116 116),Z2652,Z2652⟩,Z3521⟩,⟨⟨Z503,(R (R (R Z5455 u38 38) u96 96) u102 102),Z503,Z503⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6783 u68 68) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2881 u24 24),Z3735⟩,⟨⟨Z702,(R (R Z5801 u38 38) u102 102),Z702,Z702⟩,⟨Z2131,(R Z7034 u116 116),Z2131,Z2131⟩,(R Z3093 u28 28),Z4296⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5051 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z6264,Z980,Z980⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7495 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5249 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1364 u28 28),(R Z6519 u94 94),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2739 113),(R (R Z7682 u28 28) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3579⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6817 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2943 113),Z3773⟩,⟨⟨(R u15 Z732 15),(R Z5847 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z2165 108),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3151 127),(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5093 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1071 u81 81),(R (R (R Z6361 u24 24) u88 88) u98 98),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u49 Z2518 49),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u1 Z415 1),(R Z5307 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z6591 u99 99) u116 116),Z1393,Z1393⟩,⟨Z2788,(R Z7757 u98 98),Z2788,Z2788⟩,Z3619⟩,⟨⟨(R Z612 u68 68),(R Z5689 u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1911,Z6893,Z1911,Z1911⟩,(R Z2991 u26 26),Z3830⟩,⟨⟨(R u79 Z757 79),(R Z5959 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2241 u99 99),(R Z7129 u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3195,Z4798⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5145 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1148,(R (R Z6398 u24 24) u88 88),Z1148,Z1148⟩,⟨(R u49 Z2546 49),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨Z472,(R Z5370 u96 96),Z472,Z472⟩,⟨(R Z1495 u94 94),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 Z2826 63),Z3665⟩,⟨⟨(R u79 Z660 79),(R Z5735 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6959 u28 28),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 Z3025 63),Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6047 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2330,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2330,Z2330⟩,(R Z3228 u94 94),(R Z4899 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21976 ok21976)
